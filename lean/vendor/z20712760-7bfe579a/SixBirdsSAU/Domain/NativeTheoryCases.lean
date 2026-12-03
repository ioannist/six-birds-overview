import SixBirdsSAU.Framework.NativeTheoryJudgment
import SixBirdsSAU.Domain.SignatureSyntaxCases
import SixBirdsSAU.Domain.DeclaredInstrumentCases

/-!
The original imaginary bridge is realized on its literal three real shadows
and four complex phases. Native completion values retain the original named
layer data and operations. Package audits derive the actual saturation and
square-descent/non-descent laws. All original lower-claim instrument policies
survive the declared lift. A changed package audit and missing submitted proof
remain meaningful failures despite an unchanged mathematical certificate.
-/

noncomputable section
namespace SixBirdsSAU.Domain.NativeTheoryCases
open Framework Framework.AuditedErasure Framework.NativeTheoryJudgment
open Framework.DeclaredInstrumentJudgment ImaginaryDefinitions

/-- The existing lower layer data are packaged at every literal lower state. -/
def lowerPackage : TheoryPackage :=
  LensDistinctions.fullPackage (id : RealShadow → RealShadow)
    (fun _ => realShadowLayer)
    (fun data => ∀ H, data.defect H ≠ data.passThreshold)

/-- The existing promoted data retain their actual expression and shadow. -/
def promotedPackage : TheoryPackage :=
  LensDistinctions.fullPackage (id : Phase → Phase)
    (fun _ => fourPhaseCarrier)
    (fun data => (∀ z, data.shadow (data.expression data.update z) = reversal (data.shadow z)) ∧
      ¬ ∃ lower : RealShadow → RealShadow, ∀ z, data.shadow (data.update z) = lower (data.shadow z))

def imaginaryRealization : InterfaceRealization LicensedCases.imaginaryContext where
  transition := ⟨lowerPackage, promotedPackage⟩
  lowerState := shadow
  promotedState := id
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

def originalDescriptor : SignatureSyntax.ErasedProfile :=
  ⟨SignatureSyntaxCases.rootSignature, SignatureSyntaxCases.rootProfile 2⟩

def originalInstance : AuditedErasure.RawInstance originalDescriptor :=
  ⟨literalProfile, (), LicensedCases.imaginaryContext, quarterTurn, rootAnswer,
    selectedTypingOfRealization SignatureSyntaxCases.literalRootRealization quarterTurn rfl,
    DeclaredInstrumentCases.imaginarySubmission⟩

theorem original_validated : originalInstance.Validated :=
  proof_package_submission_validated _ _ _ (updateRepresentationCertificate literalCertificate)

def comparedStates : List Phase :=
  [phaseEquiv Cases.Imaginary.C4.one, phaseEquiv Cases.Imaginary.C4.i,
    phaseEquiv Cases.Imaginary.C4.negOne, phaseEquiv Cases.Imaginary.C4.negI]

theorem compared_states_complete (z : Phase) : z ∈ comparedStates := by
  obtain ⟨c, rfl⟩ := phaseEquiv.surjective z
  cases c <;> simp [comparedStates]

theorem compared_lower_states_complete (y : RealShadow) :
    ∃ z ∈ comparedStates, imaginaryRealization.lowerState z = y := by
  obtain ⟨z, same⟩ := shadow_surjective y
  exact ⟨z, compared_states_complete z, same⟩

theorem native_package_audits (states : List Phase) : imaginaryRealization.packageAudits states := by
  intro z _
  refine ⟨?_, square_descends, quarter_does_not_descend⟩
  intro H passes
  change halfStepDefect H = 0 at passes
  have one := halfStepDefect_one H
  change halfStepDefect H = 1 at one
  rw [one] at passes
  cases passes

theorem original_layer_data_retained (y : RealShadow) (z : Phase) :
    lowerPackage.completion y = promotionBridge.lowerLayer ∧
    promotedPackage.completion z = promotionBridge.promotedLayer ∧
    imaginaryRealization.lowerState z = promotionBridge.lowerInterface z ∧
    imaginaryRealization.promotedState z = promotionBridge.promotedInterface z :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem original_leaf_policies_retained (claim : PhaseClaim) :
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).vis (.lower claim) =
      ImaginaryDefinitions.imaginaryInstrument.vis claim ∧
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).theta (.lower claim) =
      ImaginaryDefinitions.imaginaryInstrument.theta claim ∧
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).bridgePolicy =
      ImaginaryDefinitions.imaginaryInstrument.bridgePolicy ∧
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).auditPolicy (.lower claim) =
      ImaginaryDefinitions.imaginaryInstrument.auditPolicy claim ∧
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).sourcePolicy (.lower claim) =
      ImaginaryDefinitions.imaginaryInstrument.sourcePolicy claim ∧
    (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument).nonclaimRegister (.lower claim) =
      ImaginaryDefinitions.imaginaryInstrument.nonclaimRegister claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem original_instrument_ready :
    instrumentReady originalInstance (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      DeclaredInstrumentCases.imaginaryInstrument :=
  registered_ready originalInstance original_validated

theorem original_comparisons_declared : comparisonsDeclared originalInstance comparedStates :=
  complete_ledger_comparisons originalInstance original_validated comparedStates compared_states_complete

theorem original_native_license :
    Claims (NativeTheoryJudgment.context originalInstance imaginaryRealization comparedStates
      DeclaredInstrumentCases.imaginaryInstrument)
      (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      imaginaryRealization.transition
      (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument)
      .useful PaperClaimStatus.accepted :=
  (native_useful_iff _ _ _ _ _).mpr
    ⟨original_validated, original_instrument_ready, native_package_audits comparedStates,
      original_comparisons_declared⟩

theorem native_strictness_and_same_return :
    Strict (fun z => lowerPackage.lens (imaginaryRealization.lowerState z))
      (fun z => promotedPackage.lens (imaginaryRealization.promotedState z)) ∧
    originalInstance.bridge.returns originalInstance.typing.decodedExpression originalInstance.answer ∧
    originalInstance.profile.lowerNonclaims originalInstance.problem originalInstance.answer := by
  have sound := native_soundness _ _ _ _ _ original_native_license
  exact ⟨sound.2.2.2.1, sound.2.2.2.2.1, sound.2.2.2.2.2.1⟩

/-- Only the package audit changes; its carrier, lens and actual layer data stay fixed. -/
def wrongAuditPackage : TheoryPackage :=
  { lowerPackage with auditFunctional := fun data => data.passThreshold = 1 }

def wrongAuditRealization : InterfaceRealization LicensedCases.imaginaryContext where
  transition := ⟨wrongAuditPackage, promotedPackage⟩
  lowerState := shadow
  promotedState := id
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

theorem changed_package_audit_fails : ¬ wrongAuditRealization.packageAudits comparedStates := by
  intro passes
  have wrong := (passes (phaseEquiv Cases.Imaginary.C4.one) (by simp [comparedStates])).1
  change (0 : Nat) = 1 at wrong
  cases wrong

theorem unchanged_certificate_does_not_pass_changed_audit :
    originalInstance.Validated ∧
    (∀ y : RealShadow, wrongAuditPackage.completion y = lowerPackage.completion y) ∧
    ¬ Claims (NativeTheoryJudgment.context originalInstance wrongAuditRealization comparedStates
      DeclaredInstrumentCases.imaginaryInstrument)
      (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      wrongAuditRealization.transition
      (nativeInstrument wrongAuditRealization DeclaredInstrumentCases.imaginaryInstrument)
      .useful PaperClaimStatus.accepted :=
  ⟨original_validated, fun _ => rfl,
    failed_package_audit_blocks _ _ _ _ _ changed_package_audit_fails⟩

def missingInstance : AuditedErasure.RawInstance originalDescriptor :=
  { originalInstance with submission := emptySubmission _ _ _ }

theorem true_packages_do_not_supply_submission :
    imaginaryRealization.packageAudits comparedStates ∧
    RepresentationSAU missingInstance.bridge missingInstance.promoted missingInstance.answer ∧
    ¬ Claims (NativeTheoryJudgment.context missingInstance imaginaryRealization comparedStates
      DeclaredInstrumentCases.imaginaryInstrument)
      (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      imaginaryRealization.transition
      (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument)
      .useful PaperClaimStatus.accepted := by
  refine ⟨native_package_audits _, ⟨updateRepresentationCertificate literalCertificate⟩, ?_⟩
  apply missing_submission_blocks
  intro checked
  have wrong := checked .saturation
  change false = true at wrong
  cases wrong


theorem original_native_lower_claim :
    Claims (NativeTheoryJudgment.context originalInstance imaginaryRealization comparedStates
      DeclaredInstrumentCases.imaginaryInstrument)
      (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      imaginaryRealization.transition
      (nativeInstrument imaginaryRealization DeclaredInstrumentCases.imaginaryInstrument)
      (.lower .squareDescends) PaperClaimStatus.accepted := by
  refine ⟨⟨rfl, rfl, native_package_audits _, original_validated .audit, ?_⟩, rfl⟩
  exact DeclaredInstrumentCases.imaginary_original_lower_claim_licensed.1.2

def permissiveScope : Scope LicensedCases.imaginaryContext :=
  { certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer with
    ledger := ⟨InstrumentLicensing.declaredFields, fun _ => True⟩ }

/-- Metadata permission cannot supply a false original mathematical leaf. -/
def permissiveInstrument : InstrumentFor LicensedCases.imaginaryContext :=
  { DeclaredInstrumentCases.imaginaryInstrument with
    vis := fun _ => .visible
    theta := fun _ => True
    auditPolicy := fun _ => True
    sourcePolicy := fun _ => True
    nonclaimRegister := fun _ => False }

theorem permissive_leaf_checks_pass :
    permissiveInstrument.Checks quarterTurn permissiveScope (.lower .quarterDescends) :=
  ⟨Or.inl (by decide), True.intro, rfl, True.intro, True.intro, not_false⟩

theorem false_lower_leaf_rejected :
    permissiveInstrument.Checks quarterTurn permissiveScope (.lower .quarterDescends) ∧
    imaginaryRealization.packageAudits comparedStates ∧
    ¬ Claims (NativeTheoryJudgment.context originalInstance imaginaryRealization comparedStates
      permissiveInstrument) permissiveScope imaginaryRealization.transition
      (nativeInstrument imaginaryRealization permissiveInstrument)
      (.lower .quarterDescends) PaperClaimStatus.accepted := by
  refine ⟨permissive_leaf_checks_pass, native_package_audits _, ?_⟩
  intro licensed
  exact quarter_does_not_descend licensed.1.2.2.2.2.2.1


/-- An empty list cannot omit the native audit inputs of the actual strictness proof. -/
theorem empty_ledger_cannot_hide_changed_audit :
    originalInstance.Validated ∧
    wrongAuditRealization.packageAudits [] ∧
    ¬ Claims (NativeTheoryJudgment.context originalInstance wrongAuditRealization []
      DeclaredInstrumentCases.imaginaryInstrument)
      (certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      wrongAuditRealization.transition
      (nativeInstrument wrongAuditRealization DeclaredInstrumentCases.imaginaryInstrument)
      .useful PaperClaimStatus.accepted := by
  refine ⟨original_validated, ?_, empty_comparison_ledger_blocks _ _ _ _⟩
  intro z member
  cases member

end SixBirdsSAU.Domain.NativeTheoryCases
end
