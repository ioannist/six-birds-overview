import C4.Examples.Codec
/-! Executable protected management semantics for the recreated deployment.
Native/observer records are not modified by this state transformer. Its quiet
input means a checked fund/empty-buffer/no-pending boundary, not an unchecked
claim that every intermediate deployment state is globally safe. -/
namespace C4.Deployment
open C4.Examples.Codec
structure Control where
 mode : Nat
 activeA : List Nat
 activeB : List Nat
 stagedA : Option (List Nat)
 stagedB : Option (List Nat)
 approved : Option (List Nat × List Nat)
 procedures : Nat
 validations : Nat
 work : Nat
 ordinal : Nat
 deriving DecidableEq,Repr

inductive Error where
 | wrongMode | pending | denied | quota | artifact | stale | incoherent
 | validation (fault : Option C4.Examples.Codec.Fault)
 deriving DecidableEq,Repr
structure Outcome where
 next : Control
 admitted : Bool
 error : Option Error
 deriving DecidableEq,Repr

def ownPairs : List (List Nat) := [[0,0],[0,1],[1,0],[1,1]]
def pairOK (a b : List Nat) : Prop :=
  ∀ x∈ownPairs,(interpret a x).bind (interpret b)=some x
instance (a b : List Nat) : Decidable (pairOK a b) := by
 unfold pairOK
 infer_instance

def interpretOK (a b : Option (List Nat)) : Bool :=
 match a,b with
 | some x,some y=>decide (pairOK x y)
 | _,_=>false

def trial (s : Control) (engine : Bool) (xs : List (List Nat)) : Outcome :=
 match xs with
 | [] => ⟨{s with approved:=s.stagedA.bind (fun a=>s.stagedB.map (fun b=>(a,b))),mode:=5},true,none⟩
 | own::tail=>
   let enc := C4.Examples.Codec.run (s.stagedA.getD []) own s.validations true engine
   let a := {s with validations:=enc.wallet,work:=s.work+enc.work}
   match enc.output with
   | none=>⟨a,true,some (.validation enc.fault)⟩
   | some wire=>
     let dec := C4.Examples.Codec.run (s.stagedB.getD []) wire a.validations true engine
     let b := {a with validations:=dec.wallet,work:=a.work+dec.work}
     if dec.output=some own then trial b engine tail
     else ⟨b,true,some (.validation dec.fault)⟩

def expected (cmd : Nat) : Nat := cmd
-- Modes 0 old,1 drain,2 paused,3 stageA,4 stageB,5 validated,
-- 6 installedA,7 installedB,8 new. Command ordinal 0..7.
def step (s : Control) (cmd : Nat) (quiet permitted engine : Bool)
    (artifact : Option (List Nat)) : Outcome :=
 if cmd≥8 ∨ s.mode≠expected cmd then ⟨s,false,some .wrongMode⟩ else
 if cmd=1 ∧ !quiet then ⟨s,false,some .pending⟩ else
 if !permitted then ⟨s,false,some .denied⟩ else
 if s.procedures=0 then ⟨s,false,some .quota⟩ else
 let d := {s with procedures:=s.procedures-1,work:=s.work+1,ordinal:=s.ordinal+1}
 match cmd with
 | 0=>⟨{d with mode:=1},true,none⟩
 | 1=>⟨{d with mode:=2},true,none⟩
 | 2 | 3=> match artifact with
   | none=>⟨d,true,some .artifact⟩
   | some xs=> if xs.length≠2 ∨ ¬ xs.all (fun n=>decide (n<256)) then ⟨d,true,some .artifact⟩ else
       let copied:=xs.map id
       let next := if cmd=2 then {d with mode:=3,stagedA:=some copied,work:=d.work+xs.length}
         else {d with mode:=4,stagedB:=some copied,work:=d.work+xs.length}
       ⟨next,true,none⟩
 | 4=>trial d engine ownPairs
 | 5 | 6=>if s.approved≠s.stagedA.bind (fun a=>s.stagedB.map (fun b=>(a,b))) ∨ s.approved=none then
       ⟨d,true,some .stale⟩
     else if cmd=5 then ⟨{d with mode:=6,activeA:=s.stagedA.getD []},true,none⟩
     else ⟨{d with mode:=7,activeB:=s.stagedB.getD []},true,none⟩
 | 7=>if !quiet ∨ s.approved≠some (s.activeA,s.activeB) then ⟨d,true,some .incoherent⟩
     else ⟨{d with mode:=8},true,none⟩
 | _=>⟨s,false,some .wrongMode⟩

/-- Structural invariant does not demand that unvalidated staging bytes be valid. -/
def Shape (s : Control) : Prop :=
 s.mode≤8 ∧
 (s.mode≤5 → s.activeA=[16,0] ∧ s.activeB=[32,0]) ∧
 (5≤s.mode → ∃ a b,s.stagedA=some a ∧ s.stagedB=some b ∧
    s.approved=some (a,b) ∧ pairOK a b) ∧
 (s.mode=6 → s.activeA=s.stagedA.getD [] ∧ s.activeB=[32,0]) ∧
 (7≤s.mode → s.approved=some (s.activeA,s.activeB))

def openTraffic (s : Control) : Bool := decide (s.mode=0 ∨ s.mode=1 ∨ s.mode=8)
 theorem C4_T3_mixed_blocks_traffic (s : Control) (h:s.mode=6) : openTraffic s=false := by
  simp [openTraffic,h]
 theorem C4_T3_paused_blocks_traffic (s : Control) (h:2≤s.mode ∧ s.mode≤7) : openTraffic s=false := by
  have hn : ¬ (s.mode=0 ∨ s.mode=1 ∨ s.mode=8) := by omega
  simp [openTraffic,hn]
 theorem C4_T3_copy_is_returned (xs : List Nat) : xs.map id=xs := by simp

 theorem C4_T3_trial_preserves_procedures (s : Control) (engine : Bool) (xs) :
    (trial s engine xs).next.procedures=s.procedures := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [trial]
    split <;> try simp_all
    split <;> try simp_all

 theorem C4_T3_trial_preserves_active (s : Control) (engine : Bool) (xs) :
    (trial s engine xs).next.activeA=s.activeA ∧ (trial s engine xs).next.activeB=s.activeB := by
  induction xs generalizing s with
  | nil=>exact ⟨rfl,rfl⟩
  | cons x xs ih=>
    simp only [trial]
    split <;> try simp_all
    split <;> try simp_all

 theorem C4_T3_trial_preserves_staging (s : Control) (engine : Bool) (xs) :
    (trial s engine xs).next.stagedA=s.stagedA ∧ (trial s engine xs).next.stagedB=s.stagedB := by
  induction xs generalizing s with
  | nil=>exact ⟨rfl,rfl⟩
  | cons x xs ih=>
    simp only [trial]
    split <;> try simp_all
    split <;> try simp_all

 theorem C4_T3_trial_admitted (s : Control) (engine : Bool) (xs) :
    (trial s engine xs).admitted = true := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [trial]
    split <;> try rfl
    split <;> simp_all

 theorem C4_T3_run_output_is_interpret (a x : List Nat) (wallet : Nat) (engine : Bool)
    (v : List Nat) (h:(C4.Examples.Codec.run a x wallet true engine).output=some v) :
    interpret a x=some v := by
  unfold C4.Examples.Codec.run at h
  split_ifs at h <;> simp_all

 theorem C4_T3_trial_correct (s : Control) (engine : Bool) (xs)
    (h:(trial s engine xs).error=none) :
    ∀ x∈xs,(interpret (s.stagedA.getD []) x).bind (interpret (s.stagedB.getD []))=some x := by
  induction xs generalizing s with
  | nil=>simp
  | cons own xs ih=>
    simp only [trial] at h
    split at h
    · simp at h
    · rename_i wire he
      split at h
      · rename_i hd
        have hen := C4_T3_run_output_is_interpret _ _ _ _ wire he
        have hdn := C4_T3_run_output_is_interpret _ _ _ _ own hd
        intro x hx
        rcases List.mem_cons.mp hx with hx|hx
        · subst x
          simp [hen,hdn]
        · exact ih _ h x hx
      · simp at h

 theorem C4_T3_trial_success_mode (s : Control) (engine : Bool) (xs)
    (h:(trial s engine xs).error=none) : (trial s engine xs).next.mode=5 := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [trial] at h ⊢
    split at * <;> try simp_all
    split at * <;> try simp_all

 theorem C4_T3_trial_success_approval (s : Control) (engine : Bool) (xs)
    (h:(trial s engine xs).error=none) :
    (trial s engine xs).next.approved=s.stagedA.bind (fun a=>s.stagedB.map (fun b=>(a,b))) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [trial] at h ⊢
    split at * <;> try simp_all
    split at * <;> try simp_all

set_option maxHeartbeats 1000000 in
/-- A successful admitted management step debits the procedure account exactly once. -/
 theorem C4_T3_procedure_debit (s : Control) (cmd : Nat) (quiet permitted engine : Bool)
    (code : Option (List Nat))
    (h:(step s cmd quiet permitted engine code).admitted=true) :
    (step s cmd quiet permitted engine code).next.procedures=s.procedures-1 := by
  have hc : cmd < 8 := by
    by_contra hn
    have h8 : cmd ≥ 8 := Nat.le_of_not_gt hn
    simp [step, h8] at h
  interval_cases cmd <;>
    aesop (add simp [step, expected, C4_T3_trial_preserves_procedures])

/-- Management preserves an arbitrary native/constituent record, not just a bit. -/
def onPair {X : Type} (s : X × Control) (cmd : Nat) (q p e : Bool)
    (code : Option (List Nat)) : X × Outcome :=
  (s.1,step s.2 cmd q p e code)
 theorem C4_T3_management_projection {X : Type} (s : X × Control) (cmd : Nat) (q p e : Bool)
    (code : Option (List Nat)) :
    (onPair s cmd q p e code).1=s.1 := rfl
end C4.Deployment

namespace C4.Deployment
open C4.Examples.Codec
 theorem C4_T3_trial_certificate (s : Control) (engine : Bool)
    (h:(trial s engine ownPairs).error=none) :
    ∃ a b,s.stagedA=some a ∧ s.stagedB=some b ∧ pairOK a b ∧
      (trial s engine ownPairs).next.approved=some (a,b) := by
  have truth:=C4_T3_trial_correct s engine ownPairs h
  cases ha:s.stagedA with
  | none=>
    have bad:=truth [0,0] (by simp [ownPairs])
    simp [ha,interpret] at bad
  | some a=>
    cases hb:s.stagedB with
    | none=>
      have bad:=truth [0,0] (by simp [ownPairs])
      simp only [ha,hb,Option.getD_some,Option.getD_none] at bad
      cases hi:interpret a [0,0] <;> simp [hi,interpret] at bad
    | some b=>
      refine ⟨a,b,rfl,rfl,?_,?_⟩
      · simpa [pairOK,ha,hb] using truth
      · simpa [ha,hb] using C4_T3_trial_success_approval s engine ownPairs h

 theorem C4_T3_trial_shape (s : Control) (engine : Bool) (hs:Shape s)
    (mode:s.mode=4) (h:(trial s engine ownPairs).error=none) :
    Shape (trial s engine ownPairs).next := by
  obtain ⟨a,b,ha,hb,hpair,happ⟩:=C4_T3_trial_certificate s engine h
  have hm:=C4_T3_trial_success_mode s engine ownPairs h
  have hac:=C4_T3_trial_preserves_active s engine ownPairs
  have hst:=C4_T3_trial_preserves_staging s engine ownPairs
  obtain ⟨bound,old,valid,mid,complete⟩:=hs
  have ho:=old (by omega)
  simp only [Shape,hm]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro _
    exact ⟨hac.1.trans ho.1,hac.2.trans ho.2⟩
  · intro _
    exact ⟨a,b,hst.1.trans ha,hst.2.trans hb,happ,hpair⟩
  · omega
  · omega

 theorem C4_T3_accounting_preserves_shape (s : Control) (p v w o : Nat)
    (hs : Shape s) :
    Shape (Control.mk s.mode s.activeA s.activeB s.stagedA s.stagedB
      s.approved p v w o) := by
  simpa [Shape] using hs

 set_option maxHeartbeats 2000000 in
 set_option maxRecDepth 16384 in
 theorem C4_T3_step_success_shape (s : Control) (cmd : Nat)
    (quiet permitted engine : Bool) (artifact) (hs:Shape s)
    (h:(step s cmd quiet permitted engine artifact).error=none) :
    Shape (step s cmd quiet permitted engine artifact).next := by
  classical
  have hb:s.mode≤8:=hs.1
  have htrialActive := C4_T3_trial_preserves_active
    {s with procedures := s.procedures - 1, work := s.work + 1, ordinal := s.ordinal + 1}
    engine ownPairs
  have htrialStaging := C4_T3_trial_preserves_staging
    {s with procedures := s.procedures - 1, work := s.work + 1, ordinal := s.ordinal + 1}
    engine ownPairs
  unfold step at h ⊢
  split_ifs at h ⊢ <;> try simp_all
  all_goals
    first
    | exact C4_T3_trial_shape _ engine (by simpa [Shape] using hs) (by simp_all [expected]) h
    | (try (split at *) <;> try simp_all [expected] <;> try omega)
  all_goals
    first
    | exact C4_T3_trial_shape _ engine
        (C4_T3_accounting_preserves_shape _ _ _ _ _ hs) rfl h
    | skip
  all_goals
    try have htmode := C4_T3_trial_success_mode _ engine ownPairs h
    try have htactive := C4_T3_trial_preserves_active _ engine ownPairs
    try have htstaging := C4_T3_trial_preserves_staging _ engine ownPairs
    try have htcert := C4_T3_trial_certificate _ engine h
    try simp [expected] at *
    unfold Shape at hs ⊢
    rcases hs with ⟨hs0,hs1,hs2,hs3,hs4⟩
    aesop

set_option maxHeartbeats 1000000 in
/-- Admission failure leaves the protected management state unchanged. -/
 theorem C4_T3_refused_is_identity (s : Control) (cmd : Nat)
    (quiet permitted engine : Bool) (artifact)
    (h:(step s cmd quiet permitted engine artifact).admitted=false) :
    (step s cmd quiet permitted engine artifact).next=s := by
  unfold step at h ⊢
  split_ifs at h ⊢ <;> try rfl <;> try simp_all
  all_goals aesop (add simp [C4_T3_trial_admitted])

end C4.Deployment
