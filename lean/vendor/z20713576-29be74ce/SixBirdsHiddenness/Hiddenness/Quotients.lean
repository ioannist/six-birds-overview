import SixBirdsHiddenness.Hiddenness.HistorySpace

/-!
Hiddenness paper §2 — module Quotients.

Current and predictive quotients of a bounded history space.
-/

namespace SixBirdsHiddenness.Hiddenness.Quotients

open SixBirdsHiddenness.Hiddenness.HistorySpace

/-- The current quotient `Q_σ^L`: histories agree on every declared
polynomial-time current observable. -/
def currentQuotient {σ : substrate.{u, v}}
    {L : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ L)
    (CurrentPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue) :
    Setoid H.History where
  r h h' := ∀ obs : CurrentPTObservable, φ_Q obs h = φ_Q obs h'
  iseqv := by
    constructor
    · intro h obs
      rfl
    · intro h h' hQ obs
      exact (hQ obs).symm
    · intro h h' h'' hQ hh' obs
      exact (hQ obs).trans (hh' obs)

/-- The predictive quotient `M_σ^L`: histories agree on every declared
witness-augmented polynomial-time observable under admissible continuations. -/
def predictiveQuotient {σ : substrate.{u, v}}
    {L : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ L)
    (WitnessAugmentedPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_M : WitnessAugmentedPTObservable → H.History → ObservableValue) :
    Setoid H.History where
  r h h' := ∀ obs : WitnessAugmentedPTObservable, φ_M obs h = φ_M obs h'
  iseqv := by
    constructor
    · intro h obs
      rfl
    · intro h h' hM obs
      exact (hM obs).symm
    · intro h h' h'' hM hh' obs
      exact (hM obs).trans (hh' obs)

/-- The canonical forget-witness map `π : M_σ^L → Q_σ^L`, sending each
predictive class to the current class containing the same representatives. -/
def forgetWitnessMap {σ : substrate.{u, v}}
    {L : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ L)
    (CurrentPTObservable : Type a)
    (WitnessAugmentedPTObservable : Type c)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue)
    (φ_M : WitnessAugmentedPTObservable → H.History → ObservableValue)
    (trivialWitnessExtension :
      CurrentPTObservable → WitnessAugmentedPTObservable)
    (trivialWitnessExtension_correct :
      ∀ obs h, φ_M (trivialWitnessExtension obs) h = φ_Q obs h) :
    Quotient (predictiveQuotient H WitnessAugmentedPTObservable φ_M) →
      Quotient (currentQuotient H CurrentPTObservable φ_Q) :=
  Quotient.lift
    (fun h => Quotient.mk (currentQuotient H CurrentPTObservable φ_Q) h) (by
    intro h h' hM
    apply Quotient.sound
    intro obs
    calc
      φ_Q obs h = φ_M (trivialWitnessExtension obs) h :=
        (trivialWitnessExtension_correct obs h).symm
      _ = φ_M (trivialWitnessExtension obs) h' :=
        hM (trivialWitnessExtension obs)
      _ = φ_Q obs h' :=
        trivialWitnessExtension_correct obs h')

/-- Witness refinement: `M_σ^L` refines `Q_σ^L`; equivalently, the
forget-witness map from predictive classes to current classes is surjective. -/
theorem witnessRefinement {σ : substrate.{u, v}}
    {L : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ L)
    (CurrentPTObservable : Type a)
    (WitnessAugmentedPTObservable : Type c)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue)
    (φ_M : WitnessAugmentedPTObservable → H.History → ObservableValue)
    (trivialWitnessExtension :
      CurrentPTObservable → WitnessAugmentedPTObservable)
    (trivialWitnessExtension_correct :
      ∀ obs h, φ_M (trivialWitnessExtension obs) h = φ_Q obs h) :
    (∀ {h h' : H.History},
      (predictiveQuotient H WitnessAugmentedPTObservable φ_M).r h h' →
        (currentQuotient H CurrentPTObservable φ_Q).r h h') ∧
      Function.Surjective
        (forgetWitnessMap H CurrentPTObservable WitnessAugmentedPTObservable
          φ_Q φ_M trivialWitnessExtension trivialWitnessExtension_correct) := by
  constructor
  · intro h h' hM obs
    calc
      φ_Q obs h = φ_M (trivialWitnessExtension obs) h :=
        (trivialWitnessExtension_correct obs h).symm
      _ = φ_M (trivialWitnessExtension obs) h' :=
        hM (trivialWitnessExtension obs)
      _ = φ_Q obs h' :=
        trivialWitnessExtension_correct obs h'
  · intro q
    refine Quotient.inductionOn q ?_
    intro h
    exact ⟨Quotient.mk (predictiveQuotient H WitnessAugmentedPTObservable φ_M) h, rfl⟩

end SixBirdsHiddenness.Hiddenness.Quotients
