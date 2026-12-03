import C4.Builder.Integration
import C4.History.Core

/-! Fixed current-state simulation. `step` receives only the current state and
current input. No initial argument depends on a future tape. A history of
unbounded length remains a growing list, not a constant finite-state claim. -/
namespace C4.Flatten
variable {S T I O:Type}

def run (step:S→I→S×O) : S→List I→S×List O
 | s,[] => (s,[])
 | s,a::as => let z:=step s a; let rest:=run step z.1 as; (rest.1,z.2::rest.2)

 theorem C4_T6_run_append (step:S→I→S×O) (s:S) (xs ys:List I) :
    run step s (xs++ys)=
    let first:=run step s xs
    let last:=run step first.1 ys
    (last.1,first.2++last.2) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>simp only [List.cons_append,run];rw [ih]

 theorem C4_T6_run_output_length (step:S→I→S×O) (s:S) (xs:List I) :
    (run step s xs).2.length=xs.length := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>simp [run,ih]

 theorem C4_T6_prefix_causality (step:S→I→S×O) (s:S) (xs ys zs:List I) :
    ((run step s (xs++ys)).2.take xs.length)=
    ((run step s (xs++zs)).2.take xs.length) := by
  simp only [C4_T6_run_append]
  have len:=C4_T6_run_output_length step s xs
  rw [←len]
  simp

def flatStep (q:S→T) (d:T→Option S) (step:S→I→S×O) (t:T) (i:I) : Option (T×O) :=
  (d t).map (fun s=>let z:=step s i; (q z.1,z.2))

 theorem C4_T6_local_simulation (q:S→T) (d:T→Option S) (step:S→I→S×O)
    (inverse:∀ s,d (q s)=some s) (s:S) (i:I) :
    flatStep q d step (q s) i=some (q (step s i).1,(step s i).2) := by
  simp [flatStep,inverse]

def flatRun (q:S→T) (d:T→Option S) (step:S→I→S×O) : T→List I→Option (T×List O)
 | t,[]=>some (t,[])
 | t,i::is=>(flatStep q d step t i).bind (fun z=>
    (flatRun q d step z.1 is).map (fun out=>(out.1,z.2::out.2)))

 theorem C4_T6_finite_word_simulation (q:S→T) (d:T→Option S) (step:S→I→S×O)
    (inverse:∀ s,d (q s)=some s) (s:S) (xs:List I) :
    flatRun q d step (q s) xs=some (q (run step s xs).1,(run step s xs).2) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>
      simp only [flatRun,C4_T6_local_simulation q d step inverse]
      simp only [Option.bind_some]
      rw [ih]
      rfl

 theorem C4_T6_input_prefix_current_state (step:S→I→S×O) (s:S)
    (xs ys:List I) (h:xs=ys) (q:S→T) :
    q (run step s xs).1=q (run step s ys).1 := by rw [h]

 theorem C4_T6_bad_decode_not_replaced (q:S→T) (d:T→Option S) (step:S→I→S×O)
    (t:T) (s:S) (i:I) (h:d t=some s) :
    flatStep q d step t i=some (q (step s i).1,(step s i).2) := by simp [flatStep,h]

/-- Concrete record flattening: actual stored code and supports remain fields. -/
abbrev Stored (N K:Type) := C4.Builder.Integration.Carried N K
abbrev Tupled (N K:Type) := N × C4.Builder.Work × C4.Builder.Work × Nat × Nat × K

def encodeStored {N K:Type} (s:Stored N K) : Tupled N K :=
 (s.native,s.a,s.b,s.linkA,s.linkB,s.kit)
def decodeStored {N K:Type} (t:Tupled N K) : Stored N K :=
 ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2⟩
 theorem C4_T6_actual_store_roundtrip {N K:Type} (s:Stored N K) :
    decodeStored (encodeStored s)=s := by cases s;rfl
 theorem C4_T6_actual_store_injective {N K:Type} :
    Function.Injective (@encodeStored N K) := by
  intro s t h
  have e:=congrArg decodeStored h
  simpa only [C4_T6_actual_store_roundtrip] using e

/-- Finite control and a fixed interpreter do not mean that an unbounded audit
word occupies a bounded amount of storage. -/
 theorem C4_T6_history_can_grow (n:Nat) :
    ∃ h:List Bool,h.length>n := ⟨List.replicate (n+1) false,by simp⟩

 theorem C4_T6_finite_horizon_histories [Finite I] (n:Nat) :
    Finite (Fin n→I) := inferInstance
end C4.Flatten
