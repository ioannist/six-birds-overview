import SixBirdsHiddenness.Hiddenness.Quotients

/-!
Hiddenness paper §6 — module WitnessContent.

Predictive witness content in a selected carrier.
-/

namespace SixBirdsHiddenness.Hiddenness.WitnessContent

open SixBirdsHiddenness.Hiddenness.HistorySpace

/-- Predictive witness content: two histories in the finite carrier support
have the same current quotient class but distinct predictive quotient
classes, so `M_σ^L` strictly refines `Q_σ^L` on the selected carrier. -/
def predictiveWitnessContent {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ LiftStateFamily)
    (Q M : Setoid H.History) : Prop :=
  ∃ h : H.History, h ∈ H.histories ∧
    ∃ h' : H.History, h' ∈ H.histories ∧
      Quotient.mk Q h = Quotient.mk Q h' ∧
        Quotient.mk M h ≠ Quotient.mk M h'

end SixBirdsHiddenness.Hiddenness.WitnessContent
