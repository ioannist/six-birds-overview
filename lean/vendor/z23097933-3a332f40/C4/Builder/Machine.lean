import C4.Builder.Lowering
namespace C4.Builder
structure Rights where
 invoke : Bool:=true
 engine : Bool:=true
 peerRead : Bool:=true
 ownRead : Bool:=true
 store : Bool:=true
 deriving DecidableEq,Repr
structure Work where
 pc : Nat:=0
 quota : Nat:=8
 tests : Nat:=80
 work : Nat:=0
 loaded : Option (List Nat):=none
 truth : Option (List Nat):=none
 table : Option (List Nat):=none
 candidate : Option (List Nat):=none
 committed : Option (List Nat):=none
 deriving DecidableEq,Repr
structure Outcome where
 next : Work
 admitted : Bool
 error : Option String
 deriving DecidableEq,Repr

def program : Role → List Nat
 | .A=>[80,81,82] | .B=>[64,65,66,67,68]

def evaluateRows (source : List Nat) : List (List Nat) → Work → List Nat → Outcome
 | [],s,acc=>⟨{s with truth:=some acc},true,none⟩
 | x::xs,s,acc=>
   let r:=runBit source x s.tests
   let next:={s with tests:=r.tests,work:=s.work+r.work}
   match r.output with
   | none=>⟨next,true,r.error⟩
   | some v=>evaluateRows source xs next (acc++[v])

def makeTable (truth : List Nat) (mask : Fin 2) : List Nat :=
 (ownPairs.zip truth).map (fun p=>4*((p.1[0]!+mask.val)%2)+2*p.1[1]!+p.2)

def step (role : Role) (s : Work) (op : Nat) (peer : Option (List Nat))
    (mask : Fin 2) (rights : Rights) : Outcome :=
 if !rights.invoke then ⟨s,false,some "invoke_denied"⟩ else
 if s.quota=0 then ⟨s,false,some "step_quota"⟩ else
 let d:={s with pc:=s.pc+1,quota:=s.quota-1,work:=s.work+3}
 if !rights.engine then ⟨d,true,some "engine_missing"⟩ else
 if op∉program role then ⟨d,true,some "opcode"⟩ else
 if op=64 ∨ op=80 then
   if !rights.peerRead then ⟨d,true,some "peer_denied"⟩ else
   match peer with
   | none=>⟨d,true,some "peer_absent"⟩
   | some data=>
     if !validBytes data then ⟨d,true,some "peer_shape"⟩ else
     let loaded:={d with loaded:=some (data.map id),work:=d.work+data.length}
     if op=80 then
       if data.length=4 ∧ data.all (fun x=>decide (x<8)) then
         ⟨{loaded with table:=some (data.map id)},true,none⟩
       else ⟨loaded,true,some "graph_shape"⟩
     else ⟨loaded,true,none⟩
 else if op=65 then
   match d.loaded with
   | none=>⟨d,true,some "primitive_missing"⟩
   | some p=>evaluateRows p ownPairs d []
 else if op=66 then
   if !rights.ownRead then ⟨d,true,some "own_mask_denied"⟩ else
   match d.truth with
   | none=>⟨d,true,some "truth_missing"⟩
   | some xs=>⟨{d with table:=some (makeTable xs mask),work:=d.work+5*(ownPairs.zip xs).length},true,none⟩
 else if op=67 ∨ op=81 then
   match d.table with
   | none=>⟨d,true,some "graph_missing"⟩
   | some t=>
     let r:=lower role t d.tests rights.engine
     ⟨{d with candidate:=r.output,tests:=r.tests,work:=d.work+r.work},true,r.error⟩
 else
   if !rights.store then ⟨d,true,some "store_denied"⟩ else
   match d.candidate with
   | none=>⟨d,true,some "candidate_missing"⟩
   | some c=>
     let next:={d with committed:=some (c.map id),work:=d.work+c.length}
     ⟨next,true,if validBytes c 2 ∧ c.length=2 then none else some "commit_shape"⟩

structure RunResult where
 next : Work
 error : Option String
 deriving DecidableEq,Repr

def run (role : Role) (peer : Option (List Nat)) (mask : Fin 2) (rights : Rights) :
    List Nat → Work → RunResult
 | [],s=>⟨s,none⟩
 | op::ops,s=>
   let out:=step role s op peer mask rights
   match out.error with
   | some e=>⟨out.next,some e⟩
   | none=>run role peer mask rights ops out.next

def fresh : Work := {}
def allRights : Rights := {}
def Blank (s : Work) : Prop :=
 s.loaded=none ∧ s.truth=none ∧ s.table=none ∧ s.candidate=none ∧ s.committed=none
instance (s : Work) : Decidable (Blank s) := by unfold Blank;infer_instance

 theorem C4_T4_blank_step (role : Role) (s : Work) (op) (mask) (r : Rights)
    (h:Blank s) : Blank (step role s op none mask r).next := by
 rcases h with ⟨hl,ht,hg,hc,ho⟩
 let d : Work := {s with pc:=s.pc+1,quota:=s.quota-1,work:=s.work+3}
 have hnext : (step role s op none mask r).next = s ∨
     (step role s op none mask r).next = d := by
   rcases r with ⟨invoke,engine,peerRead,ownRead,store⟩
   cases invoke <;> cases engine <;> cases peerRead <;> cases ownRead <;> cases store <;>
     simp [step, d, hl, ht, hg, hc, ho] <;>
     split_ifs <;> simp_all [d]
 rcases hnext with hs | hd
 · rw [hs]
   exact ⟨hl,ht,hg,hc,ho⟩
 · rw [hd]
   exact ⟨hl,ht,hg,hc,ho⟩

 theorem C4_T4_no_peer_no_construction (role : Role) (ops : List Nat) (s : Work)
    (mask) (r : Rights) (h:Blank s) : Blank (run role none mask r ops s).next := by
 induction ops generalizing s with
 | nil=>exact h
 | cons op ops ih=>
   have one:=C4_T4_blank_step role s op mask r h
   simp only [run]
   cases he:(step role s op none mask r).error with
   | some e=>exact one
   | none=>exact ih _ one

 theorem C4_T4_all_words_need_input (role : Role) (ops : List Nat) (mask) (r : Rights) :
    (run role none mask r ops fresh).next.committed=none :=
 (C4_T4_no_peer_no_construction role ops fresh mask r ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.2.2

 theorem C4_T4_parameter_retuning_cannot_supply_input (mask : Fin 2) :
    (run .B none mask allRights (program .B) fresh).next.committed=none :=
 C4_T4_all_words_need_input .B _ _ _

 theorem C4_T4_B_actual_output (mask : Fin 2) :
    (run .B (some [0,1,2]) mask allRights (program .B) fresh).next.committed=some [33,mask.val] := by
 fin_cases mask <;> decide

 theorem C4_T4_B_actual_graph (mask : Fin 2) :
    (run .B (some [0,1,2]) mask allRights (program .B) fresh).next.table=
      some (makeTable [0,1,1,0] mask) := by fin_cases mask <;> decide

 theorem C4_T4_A_actual_return_consumption (mask : Fin 2) :
    (run .A (run .B (some [0,1,2]) mask allRights (program .B) fresh).next.table
       mask allRights (program .A) fresh).next.committed=some [17,mask.val] := by
 fin_cases mask <;> decide

 theorem C4_T4_B_actual_accounts (mask : Fin 2) :
    let r:=run .B (some [0,1,2]) mask allRights (program .B) fresh
    r.error=none ∧ r.next.quota=3 ∧ r.next.tests=44 ∧ r.next.work=220 := by
 fin_cases mask <;> decide

 theorem C4_T4_A_actual_accounts (mask : Fin 2) :
    let t:=(run .B (some [0,1,2]) mask allRights (program .B) fresh).next.table
    let r:=run .A t mask allRights (program .A) fresh
    r.error=none ∧ r.next.quota=5 ∧ r.next.tests=64 ∧ r.next.work=95 := by
 fin_cases mask <;> decide

 theorem C4_T4_store_failure_retains_candidate :
    let r:=run .A (some [4,7,1,2]) 1 {allRights with store:=false} (program .A) fresh
    r.next.candidate=some [17,1] ∧ r.next.committed=none ∧ r.next.tests=64 ∧ r.next.work=93 := by decide

 theorem C4_T4_engine_failure_keeps_admitted_debit :
    step .A fresh 80 (some [4,7,1,2]) 1 {allRights with engine:=false}=
    ⟨{fresh with pc:=1,quota:=7,work:=3},true,some "engine_missing"⟩ := by decide

 theorem C4_T4_preloaded_fallback_is_different_initialization :
    (run .A none 1 allRights [81,82] {fresh with table:=some [4,7,1,2]}).next.committed=some [17,1] ∧
    (run .A none 1 allRights [81,82] fresh).next.committed=none := by decide

 theorem C4_T4_compatible_program_append (role : Role) (peer : Option (List Nat)) (mask)
    (rights) (a b : List Nat) (s : Work)
    (h:(run role peer mask rights a s).error=none) :
    run role peer mask rights (a++b) s =
      run role peer mask rights b (run role peer mask rights a s).next := by
   induction a generalizing s with
   | nil=>rfl
   | cons op ops ih=>
     simp only [List.cons_append,run] at h ⊢
     cases he:(step role s op peer mask rights).error with
     | some f=>simp [he] at h
     | none=>
       simp only [he] at h ⊢
       exact ih _ h

 theorem C4_T4_fresh_is_blank : Blank fresh := ⟨rfl,rfl,rfl,rfl,rfl⟩

end C4.Builder
