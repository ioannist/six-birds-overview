import SixBirdsHiddenness.Hiddenness.VisibilityCoupling
import SixBirdsHiddenness.Hiddenness.WitnessContent
import SixBirdsHiddenness.Hiddenness.LoopAction

/-!
Hiddenness paper §7 — module CSLCore.

Typed CSL core lemma. This formalizes the four structural clauses over
the finite carrier; the empirical hardening cited by the paper is not a
Lean proof obligation.
-/

namespace SixBirdsHiddenness.Hiddenness.CSLCore

open SixBirdsHiddenness.Hiddenness.HistorySpace
open SixBirdsHiddenness.Hiddenness.AutonomousLift
open SixBirdsHiddenness.Hiddenness.VisibilityCoupling
open SixBirdsHiddenness.Hiddenness.WitnessContent
open SixBirdsHiddenness.Hiddenness.LoopAction

/-- CSL core lemma: over a selected finite carrier, exposure dissolves
M-vs-Q loop-action asymmetry, non-exposure preserves it under the stated
loop-richness premise, absence of predictive witness content collapses
Q/M class distinction on support, and strength-indexed variants depend
only on the binary exposure predicate. -/
theorem cslCore {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H)
    (Q M : Setoid H.History)
    (C : traceFingerprintLoopClass H Q M)
    (CurrentPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue)
    (StrengthIndex : Type s)
    (strengthDecision : StrengthIndex → Prop)
    (loop_state_detection :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
            L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h)
    (exposure_observable_detects_state_change :
      ∀ (obs : CurrentPTObservable) (f : L.State → ObservableValue),
        (∃ h h' : H.History,
          h ∈ H.histories ∧ h' ∈ H.histories ∧
            f (L.sigma_L h) ≠ f (L.sigma_L h')) →
          (∀ h : H.History, h ∈ H.histories → φ_Q obs h = f (L.sigma_L h)) →
            ∀ ℓ : C.Loop, ℓ ∈ C.loops →
              ∀ h : H.History, h ∈ H.histories →
                C.actHistory ℓ h ∈ H.histories →
                  L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h →
                    φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h)
    (loop_q_action_via_observable :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          C.actHistory ℓ h ∈ H.histories →
            ∀ obs : CurrentPTObservable,
              φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h →
                loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h)
    (loop_preservation_witness :
      ¬ visibilityCoupling L CurrentPTObservable φ_Q →
        ∀ h : H.History, h ∈ H.histories →
          ∀ h' : H.History, h' ∈ H.histories →
            Quotient.mk Q h = Quotient.mk Q h' →
              Quotient.mk M h ≠ Quotient.mk M h' →
                ∃ ℓ : C.Loop, ℓ ∈ C.loops ∧ C.actHistory ℓ h = h')
    (mRefinesQ :
      ∀ {h h' : H.History},
        Quotient.mk M h = Quotient.mk M h' →
          Quotient.mk Q h = Quotient.mk Q h')
    (strengthDecision_eq_exposure :
      ∀ k : StrengthIndex,
        strengthDecision k ↔ visibilityCoupling L CurrentPTObservable φ_Q) :
    (visibilityCoupling L CurrentPTObservable φ_Q →
      predictiveWitnessContent H Q M →
        ∀ ℓ : C.Loop, ℓ ∈ C.loops →
          ∀ h : H.History, h ∈ H.histories →
            loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
              loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h) ∧
    (¬ visibilityCoupling L CurrentPTObservable φ_Q →
      predictiveWitnessContent H Q M → asymmetry C) ∧
    (¬ predictiveWitnessContent H Q M →
      ∀ h : H.History, h ∈ H.histories →
        ∀ h' : H.History, h' ∈ H.histories →
          (Quotient.mk Q h = Quotient.mk Q h' ↔
            Quotient.mk M h = Quotient.mk M h')) ∧
    (∀ k k' : StrengthIndex, strengthDecision k ↔ strengthDecision k') := by
  constructor
  · intro exposure _witnessContent ℓ hℓ h hh hMmove
    rcases exposure with ⟨obs, f, hf_nonconstant, hf_factor⟩
    have hAct : C.actHistory ℓ h ∈ H.histories :=
      H.histories_complete (C.actHistory ℓ h)
    have hState : L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h :=
      loop_state_detection ℓ hℓ h hh hMmove
    have hObs : φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h :=
      exposure_observable_detects_state_change obs f hf_nonconstant hf_factor
        ℓ hℓ h hh hAct hState
    exact loop_q_action_via_observable ℓ hℓ h hh hAct obs hObs
  constructor
  · intro noExposure witnessContent
    rcases witnessContent with ⟨h, hh, h', hh', hQ, hMne⟩
    rcases loop_preservation_witness noExposure h hh h' hh' hQ hMne with
      ⟨ℓ, hℓ, hAct⟩
    refine ⟨ℓ, hℓ, h, ?_, ?_⟩
    · unfold loopActionQ
      change Quotient.mk Q (C.actHistory ℓ h) = Quotient.mk Q h
      rw [hAct]
      exact hQ.symm
    · unfold loopActionM
      change Quotient.mk M (C.actHistory ℓ h) ≠ Quotient.mk M h
      rw [hAct]
      intro hEq
      exact hMne hEq.symm
  constructor
  · intro noWitness h hh h' hh'
    constructor
    · intro hQ
      exact Classical.byContradiction
        (fun hM => noWitness ⟨h, hh, h', hh', hQ, hM⟩)
    · intro hM
      exact mRefinesQ hM
  · intro k k'
    exact Iff.trans (strengthDecision_eq_exposure k)
      (Iff.symm (strengthDecision_eq_exposure k'))

/-- Dissolution uses exposure and the three loop/state/observable detection
premises only. Predictive witness content is not needed. -/
theorem dissolution_of_visibilityCoupling {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H)
    (Q M : Setoid H.History)
    (C : traceFingerprintLoopClass H Q M)
    (CurrentPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue)
    (loop_state_detection :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
            L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h)
    (exposure_observable_detects_state_change :
      ∀ (obs : CurrentPTObservable) (f : L.State → ObservableValue),
        (∃ h h' : H.History,
          h ∈ H.histories ∧ h' ∈ H.histories ∧
            f (L.sigma_L h) ≠ f (L.sigma_L h')) →
          (∀ h : H.History, h ∈ H.histories → φ_Q obs h = f (L.sigma_L h)) →
            ∀ ℓ : C.Loop, ℓ ∈ C.loops →
              ∀ h : H.History, h ∈ H.histories →
                C.actHistory ℓ h ∈ H.histories →
                  L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h →
                    φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h)
    (loop_q_action_via_observable :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          C.actHistory ℓ h ∈ H.histories →
            ∀ obs : CurrentPTObservable,
              φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h →
                loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h)
    (exposure : visibilityCoupling L CurrentPTObservable φ_Q) :
    ∀ ℓ : C.Loop, ℓ ∈ C.loops →
      ∀ h : H.History, h ∈ H.histories →
        loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
          loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h := by
  intro ℓ hℓ h hh hMmove
  rcases exposure with ⟨obs, f, hf_nonconstant, hf_factor⟩
  have hAct : C.actHistory ℓ h ∈ H.histories :=
    H.histories_complete (C.actHistory ℓ h)
  have hState : L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h :=
    loop_state_detection ℓ hℓ h hh hMmove
  have hObs : φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h :=
    exposure_observable_detects_state_change obs f hf_nonconstant hf_factor
      ℓ hℓ h hh hAct hState
  exact loop_q_action_via_observable ℓ hℓ h hh hAct obs hObs

/-- Four CSL clauses with the stronger dissolution clause. The first clause
uses exposure and the three detection premises; preservation uses non-exposure,
witness content and the connector-loop premise; degeneracy uses no witness
content and `mRefinesQ`; strength independence uses only the exposure equivalences. -/
theorem cslCore_without_dissolution_witness {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H)
    (Q M : Setoid H.History)
    (C : traceFingerprintLoopClass H Q M)
    (CurrentPTObservable : Type a)
    {ObservableValue : Type b}
    (φ_Q : CurrentPTObservable → H.History → ObservableValue)
    (StrengthIndex : Type s)
    (strengthDecision : StrengthIndex → Prop)
    (loop_state_detection :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
            L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h)
    (exposure_observable_detects_state_change :
      ∀ (obs : CurrentPTObservable) (f : L.State → ObservableValue),
        (∃ h h' : H.History,
          h ∈ H.histories ∧ h' ∈ H.histories ∧
            f (L.sigma_L h) ≠ f (L.sigma_L h')) →
          (∀ h : H.History, h ∈ H.histories → φ_Q obs h = f (L.sigma_L h)) →
            ∀ ℓ : C.Loop, ℓ ∈ C.loops →
              ∀ h : H.History, h ∈ H.histories →
                C.actHistory ℓ h ∈ H.histories →
                  L.sigma_L (C.actHistory ℓ h) ≠ L.sigma_L h →
                    φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h)
    (loop_q_action_via_observable :
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
        ∀ h : H.History, h ∈ H.histories →
          C.actHistory ℓ h ∈ H.histories →
            ∀ obs : CurrentPTObservable,
              φ_Q obs (C.actHistory ℓ h) ≠ φ_Q obs h →
                loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h)
    (loop_preservation_witness :
      ¬ visibilityCoupling L CurrentPTObservable φ_Q →
        ∀ h : H.History, h ∈ H.histories →
          ∀ h' : H.History, h' ∈ H.histories →
            Quotient.mk Q h = Quotient.mk Q h' →
              Quotient.mk M h ≠ Quotient.mk M h' →
                ∃ ℓ : C.Loop, ℓ ∈ C.loops ∧ C.actHistory ℓ h = h')
    (mRefinesQ :
      ∀ {h h' : H.History},
        Quotient.mk M h = Quotient.mk M h' →
          Quotient.mk Q h = Quotient.mk Q h')
    (strengthDecision_eq_exposure :
      ∀ k : StrengthIndex,
        strengthDecision k ↔ visibilityCoupling L CurrentPTObservable φ_Q) :
    (visibilityCoupling L CurrentPTObservable φ_Q →
      ∀ ℓ : C.Loop, ℓ ∈ C.loops →
          ∀ h : H.History, h ∈ H.histories →
            loopActionM C ℓ (Quotient.mk M h) ≠ Quotient.mk M h →
              loopActionQ C ℓ (Quotient.mk Q h) ≠ Quotient.mk Q h) ∧
    (¬ visibilityCoupling L CurrentPTObservable φ_Q →
      predictiveWitnessContent H Q M → asymmetry C) ∧
    (¬ predictiveWitnessContent H Q M →
      ∀ h : H.History, h ∈ H.histories →
        ∀ h' : H.History, h' ∈ H.histories →
          (Quotient.mk Q h = Quotient.mk Q h' ↔
            Quotient.mk M h = Quotient.mk M h')) ∧
    (∀ k k' : StrengthIndex, strengthDecision k ↔ strengthDecision k') := by
  constructor
  · exact dissolution_of_visibilityCoupling L Q M C CurrentPTObservable φ_Q
      loop_state_detection exposure_observable_detects_state_change
      loop_q_action_via_observable
  constructor
  · intro noExposure witnessContent
    rcases witnessContent with ⟨h, hh, h', hh', hQ, hMne⟩
    rcases loop_preservation_witness noExposure h hh h' hh' hQ hMne with
      ⟨ℓ, hℓ, hAct⟩
    refine ⟨ℓ, hℓ, h, ?_, ?_⟩
    · unfold loopActionQ
      change Quotient.mk Q (C.actHistory ℓ h) = Quotient.mk Q h
      rw [hAct]
      exact hQ.symm
    · unfold loopActionM
      change Quotient.mk M (C.actHistory ℓ h) ≠ Quotient.mk M h
      rw [hAct]
      intro hEq
      exact hMne hEq.symm
  constructor
  · intro noWitness h hh h' hh'
    constructor
    · intro hQ
      exact Classical.byContradiction
        (fun hM => noWitness ⟨h, hh, h', hh', hQ, hM⟩)
    · intro hM
      exact mRefinesQ hM
  · intro k k'
    exact Iff.trans (strengthDecision_eq_exposure k)
      (Iff.symm (strengthDecision_eq_exposure k'))

end SixBirdsHiddenness.Hiddenness.CSLCore
