import C4.Builder.Primitive
/-! Complete small-codebook lowering, including partial domains. The codebook
is a declared supplied host capability, not self-produced machinery. -/
namespace C4.Builder
open C4.Examples.Codec
inductive Role where | A | B deriving DecidableEq,Repr

def graphValid (table : List Nat) : Bool :=
 decide (table.length=4 ∧ table.Nodup) && table.all (fun x=>decide (x<8))

def candidates : Role → List (List Nat)
 | .A=>[[16,0],[16,1],[17,0],[17,1]]
 | .B=>[[32,0],[32,1],[33,0],[33,1]]
def domain : Role → List (List Nat) | .A=>ownPairs | .B=>wires

def graph (t : List Nat) : List (List Nat × List Nat) := ownPairs.zip (t.map wire)

def lookup {α β : Type} [DecidableEq α] : List (α×β) → α → Option β
 | [],_=>none
 | (k,v)::xs,x=>if k=x then some v else lookup xs x

def expected (role : Role) (t x : List Nat) : Option (List Nat) :=
 lookup (if role=.A then graph t else (graph t).map Prod.swap) x

def Fits (role : Role) (t code : List Nat) : Prop :=
 ∀ x∈domain role,interpret code x=expected role t x
instance (role : Role) (t code : List Nat) : Decidable (Fits role t code) := by
 unfold Fits
 infer_instance

def unique {α : Type} : List α → Option α
 | [x]=>some x | _=>none

def compile (role : Role) (t : List Nat) : Option (List Nat) :=
 if graphValid t then unique ((candidates role).filter (fun c=>decide (Fits role t c))) else none

 theorem unique_mem {α : Type} (xs : List α) (x : α) (h:unique xs=some x) : x∈xs := by
 cases xs with
 | nil=>simp [unique] at h
 | cons y ys=>
   cases ys with
   | nil=>simp [unique] at h;subst y;simp
   | cons z zs=>simp [unique] at h

 theorem C4_T4_lowering_sound (role : Role) (t code : List Nat)
    (h:compile role t=some code) : code∈candidates role ∧ Fits role t code := by
 unfold compile at h
 split at h
 · have hm:=unique_mem _ _ h
   have hh:=List.mem_filter.mp hm
   exact ⟨hh.1,of_decide_eq_true hh.2⟩
 · simp at h

 theorem C4_T4_lowering_rejects_not_representable (role : Role) (t : List Nat)
    (h:∀ c∈candidates role,¬ Fits role t c) : compile role t=none := by
 unfold compile
 split
 · have empty : (candidates role).filter (fun c=>decide (Fits role t c))=[] := by
     apply List.eq_nil_iff_forall_not_mem.mpr
     intro c hc
     obtain ⟨hm,hf⟩:=List.mem_filter.mp hc
     exact h c hm (of_decide_eq_true hf)
   simp [empty,unique]
 · rfl

def faultName : C4.Examples.Codec.Fault → String
 | .invalidCode=>"invalid_code" | .denied=>"denied" | .quotaEmpty=>"quota_empty"
 | .engineMissing=>"engine_missing" | .malformedData=>"malformed_data" | .format=>"format"

def acceptable (r : C4.Examples.Codec.Result) : Bool :=
 r.admitted && decide (r.fault=none ∨ r.fault=some .format)

structure Meter where
 tests : Nat
 work : Nat
 error : Option String
 deriving DecidableEq,Repr

/-- Executes every candidate/input call and preserves effects before a failure. -/
def meterCalls (engine : Bool) : List (List Nat × List Nat) → Nat → Meter
 | [],n=>⟨n,0,none⟩
 | (c,x)::xs,n=>
   let r:=C4.Examples.Codec.run c x n true engine
   if acceptable r then
     let tail:=meterCalls engine xs r.wallet
     {tail with work:=r.work+tail.work}
   else ⟨r.wallet,r.work,some ("lower/"++(r.fault.map faultName).getD "None")⟩

def allCalls (r : Role) := (candidates r).flatMap (fun c=>(domain r).map (fun x=>(c,x)))
structure LowerResult where
 output : Option (List Nat)
 error : Option String
 tests : Nat
 work : Nat
 deriving DecidableEq,Repr

def lower (role : Role) (t : List Nat) (tests : Nat) (engine : Bool) : LowerResult :=
 if t.length≠4 ∨ ¬ t.all (fun n=>decide (n<8)) then ⟨none,some "graph_shape",tests,0⟩ else
 if ¬ t.Nodup then ⟨none,some "graph_not_injective",tests,0⟩ else
 let m:=meterCalls engine (allCalls role) tests
 match m.error with
 | some f=>⟨none,some f,m.tests,m.work⟩
 | none=>⟨compile role t,if (compile role t).isSome then none else some "no_unique_lowering",m.tests,m.work⟩

 theorem C4_T4_metered_lowering_sound (role : Role) (t code : List Nat) (n : Nat) (engine : Bool)
    (h:(lower role t n engine).output=some code) : Fits role t code := by
 unfold lower at h
 split at h
 · simp at h
 split at h
 · simp at h
 split at h
 all_goals simp only at h
 all_goals split at h <;> try simp at h
 all_goals
   have hc : compile role t=some code := by simpa using h
   exact (C4_T4_lowering_sound role t code hc).2

 theorem C4_T4_codec_call_meaning (code x : List Nat) (n : Nat) (engine : Bool)
    (h:acceptable (C4.Examples.Codec.run code x n true engine)=true) :
    (C4.Examples.Codec.run code x n true engine).output=interpret code x := by
 unfold C4.Examples.Codec.run at h ⊢
 split_ifs at h ⊢ <;> simp_all [acceptable]

 theorem C4_T4_meter_tests_nonincrease (engine : Bool) (cs) (n : Nat) :
    (meterCalls engine cs n).tests≤n := by
 induction cs generalizing n with
 | nil=>simp [meterCalls]
 | cons p ps ih=>
   simp only [meterCalls]
   split
   · have h:=ih (C4.Examples.Codec.run p.1 p.2 n true engine).wallet
     have hw : (C4.Examples.Codec.run p.1 p.2 n true engine).wallet≤n := by
       unfold C4.Examples.Codec.run
       split_ifs <;> simp <;> omega
     exact le_trans h hw
   · unfold C4.Examples.Codec.run
     split_ifs <;> simp <;> omega

/-- The producing Python scan uses actual outputs. Under the per-call equation
above, its finite decision agrees with the pure typed graph compiler. -/
def compileUsing (role : Role) (t : List Nat)
    (answer : List Nat → List Nat → Option (List Nat)) : Option (List Nat) :=
 if graphValid t then
   unique ((candidates role).filter (fun c=>decide (∀ x∈domain role,answer c x=expected role t x)))
 else none

private theorem filter_congr_on {α : Type} (xs : List α) (p q : α→Bool)
    (h:∀ x∈xs,p x=q x) : xs.filter p=xs.filter q := by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
   have ha:=h a (by simp)
   have ht : ∀ x∈xs,p x=q x := by intro x hx;exact h x (by simp [hx])
   simp only [List.filter_cons]
   rw [ha,ih ht]

 theorem C4_T4_observed_compilation_refines (role : Role) (t : List Nat)
    (answer : List Nat → List Nat → Option (List Nat))
    (h:∀ c∈candidates role,∀ x∈domain role,answer c x=interpret c x) :
    compileUsing role t answer=compile role t := by
   have hf : (candidates role).filter (fun c=>decide (∀ x∈domain role,answer c x=expected role t x)) =
       (candidates role).filter (fun c=>decide (Fits role t c)) := by
     apply filter_congr_on
     intro c hc
     have eq : (∀ x∈domain role,answer c x=expected role t x) ↔ Fits role t c := by
       constructor
       · intro a x hx
         rw [← h c hc x hx]
         exact a x hx
       · intro a x hx
         rw [h c hc x hx]
         exact a x hx
     by_cases hp : ∀ x∈domain role,answer c x=expected role t x
     · have hq:=eq.mp hp
       have hp' : decide (∀ x∈domain role,answer c x=expected role t x) = true := by
         simpa using hp
       have hq' : decide (Fits role t c) = true := by simpa using hq
       exact hp'.trans hq'.symm
     · have hq : ¬ Fits role t c := by intro hh;exact hp (eq.mpr hh)
       have hp' : decide (∀ x∈domain role,answer c x=expected role t x) = false := by
         simpa using hp
       have hq' : decide (Fits role t c) = false := by simpa using hq
       exact hp'.trans hq'.symm
   simp [compileUsing,compile,hf]

 theorem C4_T4_frame_compile_A : compile .A [4,7,1,2]=some [17,1] := by decide
 theorem C4_T4_frame_compile_B : compile .B [4,7,1,2]=some [33,1] := by decide
 theorem C4_T4_wrong_parity_not_silently_corrected : compile .B [4,6,1,3]=none := by decide
 theorem C4_T4_noninjective_rejected : (lower .B [0,0,0,0] 80 true).error=some "graph_not_injective" := by decide
 theorem C4_T4_all_lowering_inputs : (allCalls .A).length=16 ∧ (allCalls .B).length=32 := by decide
end C4.Builder
