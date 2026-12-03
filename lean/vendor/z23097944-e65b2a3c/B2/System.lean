import B2.Signature

namespace B2

/-- Specification semantics; no code/interpreter appears in this definition. -/
structure System (σ : Signature) (X : Type) where
  step : σ.Command → X → Option X
  read : (i : σ.Observation) → X → σ.Value i

/-- A finite presentation before serialization. Every index is explicitly finite. -/
structure Presentation (σ : Signature) where
  states : Nat
  system : System σ (Fin states)

/-- Failure of a semantic command is `none`, not one of these admission issues.
These tags alone are not evidence that any corresponding predicate is true. -/
inductive AdmissionIssue where
  | malformed (offset : Nat)
  | illTyped (detail : String)
  | missingPermission (permission : Nat)
  | missingSource (source version : Nat)
  | insufficientBudget (required available : Nat)
  | noInitialInhabitant
  deriving DecidableEq, Repr

/-- Command words execute left to right; undefinedness is absorbing. -/
def run {σ : Signature} {X : Type} (S : System σ X) :
    List σ.Command → X → Option X
  | [], x => some x
  | a :: rest, x => (S.step a x).bind (run S rest)

@[simp] theorem run_nil {σ : Signature} {X : Type} (S : System σ X) (x : X) :
    run S [] x = some x := rfl

@[simp] theorem run_cons {σ : Signature} {X : Type} (S : System σ X)
    (a : σ.Command) (w : List σ.Command) (x : X) :
    run S (a :: w) x = (S.step a x).bind (run S w) := rfl

theorem run_append {σ : Signature} {X : Type} (S : System σ X)
    (u v : List σ.Command) (x : X) :
    run S (u ++ v) x = (run S u x).bind (run S v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases hs : S.step a x with
    | none => simp [run, hs]
    | some y => simpa [run, hs] using ih y

theorem no_initial_fin_zero (x : Fin 0) : False := Fin.elim0 x

end B2
