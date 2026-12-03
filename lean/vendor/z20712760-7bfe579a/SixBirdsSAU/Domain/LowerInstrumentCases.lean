import SixBirdsSAU.Framework.LowerInstrumentJudgment
import SixBirdsSAU.Domain.NativeTheoryCases
import SixBirdsSAU.Domain.LensDistinctionCases
import SixBirdsSAU.Domain.AuditedErasureCases

/-!
Native lower instruments on the original literal imaginary profile and real
polynomial value/derivative profile. Candidate and answer thresholds stay
separate; a returned certificate is not a passing lower candidate. Suppressed
answer visibility is restored by the actual audited selected constructor.
Incompatible carriers, denied bridges and false answers fail real controls.
-/
noncomputable section
namespace SixBirdsSAU.Domain.LowerInstrumentCases
open Framework Framework.AuditedErasure Framework.LowerInstrumentJudgment
open ImaginaryDefinitions

abbrev originalBridge := LicensedCases.imaginaryContext

def originalInstrument : InstrumentFor originalBridge := canonicalInstrument originalBridge

def originalProfileRealization :
    ProfileRealization originalBridge NativeTheoryCases.lowerPackage (emptyScope originalBridge)
      originalInstrument :=
  ⟨Equiv.refl _, canonicalPolicyRealization originalBridge⟩

theorem original_threshold_components (H : RealShadow → RealShadow) :
    (originalInstrument.theta (.candidate H) ↔ halfStepDefect H = 0) ∧
    (originalInstrument.theta (.answer rootAnswer) ↔ returnDefect rootAnswer = 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem all_original_candidate_thresholds_fail :
    ∀ H : RealShadow → RealShadow, ¬ originalInstrument.theta (.candidate H) :=
  (native_threshold_saturation_iff originalBridge _ _ originalProfileRealization.policies).mpr
    literalProfile_saturated

theorem original_native_lower_answer :
    Claims (context originalBridge NativeTheoryCases.lowerPackage originalInstrument quarterTurn)
      (emptyScope originalBridge) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage originalInstrument)
      (.answer rootAnswer) PaperClaimStatus.accepted :=
  canonical_validated_native_lower NativeTheoryCases.originalInstance NativeTheoryCases.original_validated
    NativeTheoryCases.lowerPackage (Equiv.refl _)

theorem original_both_instruments :
    Claims (NativeTheoryJudgment.context NativeTheoryCases.originalInstance
      NativeTheoryCases.imaginaryRealization NativeTheoryCases.comparedStates
      DeclaredInstrumentCases.imaginaryInstrument)
      (DeclaredInstrumentJudgment.certificateScope originalBridge quarterTurn rootAnswer)
      NativeTheoryCases.imaginaryRealization.transition
      (NativeTheoryJudgment.nativeInstrument NativeTheoryCases.imaginaryRealization
        DeclaredInstrumentCases.imaginaryInstrument) .useful PaperClaimStatus.accepted ∧
    Claims (context originalBridge NativeTheoryCases.lowerPackage originalInstrument quarterTurn)
      (emptyScope originalBridge) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage originalInstrument)
      (.answer rootAnswer) PaperClaimStatus.accepted ∧
    (∀ H : RealShadow → RealShadow,
      ¬ Claims (context originalBridge NativeTheoryCases.lowerPackage originalInstrument quarterTurn)
        (emptyScope originalBridge) NativeTheoryCases.lowerPackage
        (nativeInstrument originalBridge NativeTheoryCases.lowerPackage originalInstrument)
        (.candidate H) PaperClaimStatus.accepted) :=
  validated_both_contexts NativeTheoryCases.originalInstance NativeTheoryCases.original_validated
    NativeTheoryCases.imaginaryRealization NativeTheoryCases.comparedStates
    (emptyScope originalBridge) originalInstrument originalProfileRealization rfl
    _ DeclaredInstrumentCases.imaginaryInstrument NativeTheoryCases.original_instrument_ready
    (NativeTheoryCases.native_package_audits _) NativeTheoryCases.original_comparisons_declared

def suppressedOriginal : InstrumentFor originalBridge := suppressedInstrument originalBridge rootAnswer

def suppressedProfileRealization :
    ProfileRealization originalBridge NativeTheoryCases.lowerPackage
      (returnScope originalBridge quarterTurn rootAnswer) suppressedOriginal :=
  ⟨Equiv.refl _, suppressedPolicyRealization originalBridge quarterTurn rootAnswer
    (updateRepresentationCertificate literalCertificate)⟩

theorem suppressed_visibility_has_actual_return :
    suppressedOriginal.vis (.answer rootAnswer) = .suppressed ∧
    (returnScope originalBridge quarterTurn rootAnswer).records quarterTurn rootAnswer ∧
    originalBridge.returns (originalBridge.expression quarterTurn) rootAnswer ∧
    originalBridge.AuditPasses quarterTurn rootAnswer := by
  have W := updateRepresentationCertificate literalCertificate
  exact ⟨by simp [suppressedOriginal, suppressedInstrument],
    ⟨rfl, rfl, W.auditedDescent.1, W.audit⟩, W.auditedDescent.1, W.audit⟩

theorem suppressed_original_native_answer :
    Claims (context originalBridge NativeTheoryCases.lowerPackage suppressedOriginal quarterTurn)
      (returnScope originalBridge quarterTurn rootAnswer) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage suppressedOriginal)
      (.answer rootAnswer) PaperClaimStatus.accepted :=
  suppressed_native_lower originalBridge NativeTheoryCases.lowerPackage (Equiv.refl _) quarterTurn
    rootAnswer (updateRepresentationCertificate literalCertificate)

theorem suppressed_missing_return_rejected :
    ProfileAcceptedAnswer literalProfile () rootAnswer ∧
    ¬ Claims (context originalBridge NativeTheoryCases.lowerPackage suppressedOriginal quarterTurn)
      (emptyScope originalBridge) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage suppressedOriginal)
      (.answer rootAnswer) PaperClaimStatus.accepted :=
  ⟨rootAnswer_accepted, suppressed_without_return_record_blocks originalBridge _ _ _⟩

def deniedInstrument : InstrumentFor originalBridge :=
  { originalInstrument with bridgePolicy := fun _ => False }

theorem denied_bridge_does_not_refute_answer :
    ProfileAcceptedAnswer literalProfile () rootAnswer ∧
    ¬ Claims (context originalBridge NativeTheoryCases.lowerPackage deniedInstrument quarterTurn)
      (emptyScope originalBridge) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage deniedInstrument)
      (.answer rootAnswer) PaperClaimStatus.accepted :=
  ⟨rootAnswer_accepted, denied_selected_bridge_blocks originalBridge _ _ _ _ _ not_false⟩

def falseAnswer : RootCompositeAnswer := ⟨id, reversal⟩

theorem false_answer_not_accepted : ¬ ProfileAcceptedAnswer literalProfile () falseAnswer := by
  intro accepted
  have operation := accepted.2.2.1
  change (id : Phase → Phase) = quarterTurn at operation
  have atOne := congrFun operation (phaseEquiv Cases.Imaginary.C4.one)
  change phaseEquiv Cases.Imaginary.C4.one = quarterTurn (phaseEquiv Cases.Imaginary.C4.one) at atOne
  rw [quarterTurn_conjugacy] at atOne
  have impossible := phaseEquiv.injective atOne
  cases impossible

def permissiveInstrument : InstrumentFor originalBridge where
  vis := fun _ => .visible
  theta := fun _ => True
  bridgePolicy := originalBridge.admissible
  sourcePolicy := fun _ => True
  auditPolicy := fun _ => True
  nonclaimRegister := fun _ => False

theorem false_answer_metadata_checks :
    AnswerChecks originalBridge (emptyScope originalBridge) permissiveInstrument quarterTurn falseAnswer :=
  ⟨Or.inl rfl, True.intro, rfl, True.intro, True.intro, not_false⟩

theorem false_answer_rejected_despite_permissions :
    AnswerChecks originalBridge (emptyScope originalBridge) permissiveInstrument quarterTurn falseAnswer ∧
    ¬ Claims (context originalBridge NativeTheoryCases.lowerPackage permissiveInstrument quarterTurn)
      (emptyScope originalBridge) NativeTheoryCases.lowerPackage
      (nativeInstrument originalBridge NativeTheoryCases.lowerPackage permissiveInstrument)
      (.answer falseAnswer) PaperClaimStatus.accepted :=
  ⟨false_answer_metadata_checks, false_answer_blocks originalBridge _ _ _ _ _ false_answer_not_accepted⟩

theorem permissive_policy_cannot_realize_original :
    ¬ Nonempty (ProfileRealization originalBridge NativeTheoryCases.lowerPackage
      (emptyScope originalBridge) permissiveInstrument) := by
  rintro ⟨R⟩
  exact false_answer_not_accepted
    ((answer_checks_iff originalBridge _ _ R.policies _ _).mp false_answer_metadata_checks).1

theorem incompatible_empty_carrier_rejected :
    ¬ Claims (context originalBridge LensDistinctionCases.emptyPackage originalInstrument quarterTurn)
      (emptyScope originalBridge) LensDistinctionCases.emptyPackage
      (nativeInstrument originalBridge LensDistinctionCases.emptyPackage originalInstrument)
      (.answer rootAnswer) PaperClaimStatus.accepted := by
  apply incompatible_carrier_blocks
  rintro ⟨equiv⟩
  have impossible : Empty := equiv (realState Cases.Imaginary.Y3.zero)
  cases impossible

/-- The original real value-only defect data are packaged without changing the point. -/
def coefficientLowerPackage (x : ℝ) : TheoryPackage :=
  LensDistinctions.fullPackage (id : ℝ → ℝ)
    (fun _ => PolynomialJets.RealDefinitions.valueOnlyProblem x)
    (fun data => ∀ m, data.defect m ≠ data.passThreshold)

theorem coefficient_package_audit (x y : ℝ) :
    (coefficientLowerPackage x).auditFunctional ((coefficientLowerPackage x).completion y) := by
  intro m passes
  have one := PolynomialJets.RealDefinitions.value_only_defect_one x m
  change (PolynomialJets.RealDefinitions.valueOnlyProblem x).defect m = 0 at passes
  rw [one] at passes
  cases passes

def coefficientInstrument (x : ℝ) : InstrumentFor (ProfileTransferCases.coefficientBridge x) :=
  canonicalInstrument (ProfileTransferCases.coefficientBridge x)

def coefficientProfileRealization (x : ℝ) :
    ProfileRealization (ProfileTransferCases.coefficientBridge x) (coefficientLowerPackage x)
      (emptyScope (ProfileTransferCases.coefficientBridge x)) (coefficientInstrument x) :=
  ⟨Equiv.refl _, canonicalPolicyRealization _⟩

theorem coefficient_native_answer (x : ℝ) :
    Claims (context (ProfileTransferCases.coefficientBridge x) (coefficientLowerPackage x)
      (coefficientInstrument x) DualNumber.eps)
      (emptyScope (ProfileTransferCases.coefficientBridge x)) (coefficientLowerPackage x)
      (nativeInstrument (ProfileTransferCases.coefficientBridge x) (coefficientLowerPackage x)
        (coefficientInstrument x)) (.answer (PolynomialJets.derivativeAnswer x)) PaperClaimStatus.accepted :=
  canonical_validated_native_lower (AuditedErasureCases.coefficientInstance x)
    (AuditedErasureCases.coefficient_validated x) (coefficientLowerPackage x) (Equiv.refl _)

theorem coefficient_native_candidates_excluded (x : ℝ) (m : ℝ → ℝ) :
    ¬ Claims (context (ProfileTransferCases.coefficientBridge x) (coefficientLowerPackage x)
      (coefficientInstrument x) DualNumber.eps)
      (emptyScope (ProfileTransferCases.coefficientBridge x)) (coefficientLowerPackage x)
      (nativeInstrument (ProfileTransferCases.coefficientBridge x) (coefficientLowerPackage x)
        (coefficientInstrument x)) (.candidate m) PaperClaimStatus.accepted :=
  saturation_blocks_native_candidate _ _ _ _ _ (ProfileTransferCases.coefficient_saturated x) m

end SixBirdsSAU.Domain.LowerInstrumentCases
end
