import TypedWhy.Basic
namespace TypedWhy
universe u v

/-- All-information, stationary, finite-support controlled safety input. -/
structure ControlModel (S : Type u) (A : Type v) where
  states : FiniteCarrier S
  actions : FiniteCarrier A
  safe : S → Bool
  enabled : S → A → Bool
  successors : S → A → List S
  acquisition : S → A → Bool

/-- Nonempty successors prevent vacuous safe deadlocks. -/
def ControlModel.Pre {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (K : S → Prop) (s : S) : Prop :=
  C.safe s = true ∧ ∃ a, C.enabled s a = true ∧ allowed s a = true ∧
    C.successors s a ≠ [] ∧ ∀ t, t ∈ C.successors s a → K t

def ControlModel.NoAcquisition {S : Type u} {A : Type v}
    (C : ControlModel S A) (s : S) (a : A) : Bool := !(C.acquisition s a)

end TypedWhy
