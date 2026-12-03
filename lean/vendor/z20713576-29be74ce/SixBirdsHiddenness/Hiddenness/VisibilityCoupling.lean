import SixBirdsHiddenness.Hiddenness.AutonomousLift

/-!
Hiddenness paper §5 — module VisibilityCoupling.

The CSL visibility-coupling predicate.
-/

namespace SixBirdsHiddenness.Hiddenness.VisibilityCoupling

open SixBirdsHiddenness.Hiddenness.HistorySpace
open SixBirdsHiddenness.Hiddenness.AutonomousLift

/-- Visibility coupling `Exposure(L, σ)`: some declared current
observable factors through a nonconstant function of the lift's internal
determining state on the finite support of the history space. -/
def visibilityCoupling {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H)
    (CurrentPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue) : Prop :=
  ∃ obs : CurrentPTObservable,
    ∃ f : L.State → ObservableValue,
      (∃ h h' : H.History,
        h ∈ H.histories ∧ h' ∈ H.histories ∧
          f (L.sigma_L h) ≠ f (L.sigma_L h')) ∧
        ∀ h : H.History, h ∈ H.histories → φ_Q obs h = f (L.sigma_L h)

end SixBirdsHiddenness.Hiddenness.VisibilityCoupling
