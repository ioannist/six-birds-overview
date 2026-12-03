import SixBirdsHiddenness.Hiddenness.Quotients

/-!
Hiddenness paper §4 — module LoopAction.

Trace-fingerprint loop classes and their induced quotient actions.
-/

namespace SixBirdsHiddenness.Hiddenness.LoopAction

open SixBirdsHiddenness.Hiddenness.HistorySpace

/-- A trace-fingerprint loop class on a history space: a declared loop
family acting on histories by structured trace-level modifications, with
compatibility for the current and predictive quotient relations. -/
structure traceFingerprintLoopClass {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ LiftStateFamily)
    (Q M : Setoid H.History) where
  Loop : Type x
  loops : List Loop
  actHistory : Loop → H.History → H.History
  structuredTraceLevelModification : Loop → Prop
  loops_structured : ∀ ℓ : Loop, ℓ ∈ loops → structuredTraceLevelModification ℓ
  compatible_Q :
    ∀ (ℓ : Loop) {h h' : H.History},
      Q.r h h' → Q.r (actHistory ℓ h) (actHistory ℓ h')
  compatible_M :
    ∀ (ℓ : Loop) {h h' : H.History},
      M.r h h' → M.r (actHistory ℓ h) (actHistory ℓ h')

/-- The loop action on Q-classes, `ℓ · [h]_Q = [ℓ.h]_Q`. -/
def loopActionQ {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    {Q M : Setoid H.History}
    (C : traceFingerprintLoopClass H Q M)
    (ℓ : C.Loop) :
    Quotient Q → Quotient Q :=
  Quotient.lift (fun h => Quotient.mk Q (C.actHistory ℓ h)) (by
    intro h h' hQ
    apply Quotient.sound
    exact C.compatible_Q ℓ hQ)

/-- The loop action on M-classes, `ℓ · [h]_M = [ℓ.h]_M`. -/
def loopActionM {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    {Q M : Setoid H.History}
    (C : traceFingerprintLoopClass H Q M)
    (ℓ : C.Loop) :
    Quotient M → Quotient M :=
  Quotient.lift (fun h => Quotient.mk M (C.actHistory ℓ h)) (by
    intro h h' hM
    apply Quotient.sound
    exact C.compatible_M ℓ hM)

/-- M-vs-Q loop-action asymmetry: some declared loop acts trivially on
the Q-class of a history and nontrivially on its M-class. -/
def asymmetry {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    {Q M : Setoid H.History}
    (C : traceFingerprintLoopClass H Q M) : Prop :=
  ∃ ℓ : C.Loop, ℓ ∈ C.loops ∧
    ∃ h : H.History,
      loopActionQ C ℓ (Quotient.mk Q h) = Quotient.mk Q h ∧
        loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h

end SixBirdsHiddenness.Hiddenness.LoopAction
