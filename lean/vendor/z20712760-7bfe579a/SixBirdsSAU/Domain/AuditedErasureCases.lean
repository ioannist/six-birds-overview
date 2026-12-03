import SixBirdsSAU.Framework.AuditedErasure
import SixBirdsSAU.Domain.SignatureRelabellingCases

/-!
Actual original numerical polynomial instances restate their own nine roles.
Empty evidence and a failed target audit remain distinct from target formula
truth. A selected power-six root program types the original C4 certificate,
although it disagrees with the square constructor on another endomap. Thus an
individual typing map need not supply a whole-family equation.
-/

noncomputable section
namespace SixBirdsSAU.Domain.AuditedErasureCases

open Framework Framework.SignatureSyntax Framework.SignaturePresentation
open Framework.AuditedErasure Polynomial

def coefficientDescriptor : ErasedProfile :=
  ⟨SignatureSyntaxCases.coefficientSignature, SignatureSyntaxCases.coefficientProfile⟩

def coefficientInstance (x : ℝ) : AuditedErasure.RawInstance coefficientDescriptor :=
  AuditedErasure.RawInstance.fromCandidate (SignatureRelabellingCases.sourceCandidate x)

theorem coefficient_validated (x : ℝ) : (coefficientInstance x).Validated :=
  ProfileTransfer.submitted_certificate_validated _

def missingCoefficient (x : ℝ) : AuditedErasure.RawInstance coefficientDescriptor :=
  { coefficientInstance x with submission := emptySubmission _ _ _ }

theorem actual_target_truth_does_not_supply_evidence (x y : ℝ) :
    (coefficientInstance x).Validated ∧
    erase (coefficientInstance x) = erase (missingCoefficient y) ∧
    (restatement (missingCoefficient y).bridge (missingCoefficient y).promoted
      (missingCoefficient y).answer (erase (missingCoefficient y))).Validated ∧
    ¬ (missingCoefficient y).Validated := by
  refine ⟨coefficient_validated x, rfl, ?_, ?_⟩
  · exact (restated_validation_iff _ _ _ _ (missingCoefficient y).typing.roles).mpr
      ⟨(ProfileTransferCases.coefficientInstance y).certificate⟩
  · intro checked
    have present := checked .saturation
    change false = true at present
    cases present

def failedAuditBridge (x : ℝ) : RepresentationContext (ProfileTransferCases.coefficientProfile x) () :=
  { ProfileTransferCases.coefficientBridge x with gate := fun _ _ => .fail }

def failedAuditTyping (x : ℝ) : SelectedTyping (failedAuditBridge x) DualNumber.eps coefficientDescriptor :=
  selectedTypingOfRealization
    (⟨SignatureSyntaxCases.coefficientInterpretation x, Equiv.refl _, Equiv.refl _,
      fun _ => rfl⟩ : Realization (failedAuditBridge x) SignatureSyntaxCases.coefficientProfile)
    DualNumber.eps rfl

def failedAuditInstance (x : ℝ) : AuditedErasure.RawInstance coefficientDescriptor :=
  ⟨ProfileTransferCases.coefficientProfile x, (), failedAuditBridge x, DualNumber.eps,
    PolynomialJets.derivativeAnswer x, failedAuditTyping x, emptySubmission _ _ _⟩

theorem failed_audit_target_control (x y : ℝ) :
    (coefficientInstance x).Validated ∧
    erase (coefficientInstance x) = erase (failedAuditInstance y) ∧
    (failedAuditInstance y).typing.decodedExpression =
      (ProfileTransferCases.coefficientBridge y).expression DualNumber.eps ∧
    ¬ (restatement (failedAuditInstance y).bridge (failedAuditInstance y).promoted
      (failedAuditInstance y).answer (erase (failedAuditInstance y))).Validated := by
  refine ⟨coefficient_validated x, rfl, (failedAuditInstance y).typing.decoded_expression, ?_⟩
  apply target_failure_blocks _ .audit
  intro passes
  have gate := passes.2.1
  change PaperGateStatus.fail = PaperGateStatus.pass at gate
  cases gate

def sixthDescriptor : ErasedProfile := ⟨SignatureSyntaxCases.rootSignature, SignatureSyntaxCases.rootProfile 6⟩

def selectedSixthTyping : SelectedTyping
    (ProfileTransferCases.rootSchema.bridge ProfileTransferCases.fourInstance.material)
    (ProfileTransferCases.rootSchema.promoted ProfileTransferCases.fourInstance.material) sixthDescriptor where
  interpretation := SignatureSyntaxCases.rootInterpretation Cases.Imaginary.C4
  structureEquiv := Equiv.refl _
  expressionEquiv := Equiv.refl _
  selected := by
    funext x
    cases x <;> rfl
  roles := rfl

def selectedSixthInstance : AuditedErasure.RawInstance sixthDescriptor :=
  ⟨ProfileTransferCases.rootSchema.profile ProfileTransferCases.fourInstance.material,
    ProfileTransferCases.rootSchema.problem ProfileTransferCases.fourInstance.material,
    ProfileTransferCases.rootSchema.bridge ProfileTransferCases.fourInstance.material,
    ProfileTransferCases.rootSchema.promoted ProfileTransferCases.fourInstance.material,
    ProfileTransferCases.rootSchema.answer ProfileTransferCases.fourInstance.material,
    selectedSixthTyping, ProfileTransferCases.fourInstance.submitted.submission⟩

def cycleThree : Cases.Imaginary.C4 → Cases.Imaginary.C4
  | .one => .i
  | .i => .negOne
  | .negOne => .one
  | .negI => .negI

theorem selected_typing_does_not_imply_family_law :
    selectedSixthInstance.Validated ∧
    selectedSixthTyping.decodedExpression =
      (ProfileTransferCases.rootSchema.bridge ProfileTransferCases.fourInstance.material).expression
        Cases.Imaginary.quarterTurn ∧
    ¬ (∀ U, (SignatureSyntaxCases.rootPower 6).eval
      (SignatureSyntaxCases.rootInterpretation Cases.Imaginary.C4) (Environment.empty _) U =
      (ProfileTransferCases.rootSchema.bridge ProfileTransferCases.fourInstance.material).expression U) := by
  refine ⟨ProfileTransfer.submitted_certificate_validated _, selectedSixthTyping.decoded_expression, ?_⟩
  intro allInputs
  have different := congrArg (fun f => f Cases.Imaginary.C4.one) (allInputs cycleThree)
  change Cases.Imaginary.C4.one = Cases.Imaginary.C4.negOne at different
  cases different

theorem selected_sixth_erasure_restates_polynomial (x : ℝ) :
    Nonempty (NineSlots (ProfileTransferCases.coefficientBridge x) DualNumber.eps
      (PolynomialJets.derivativeAnswer x) (erase selectedSixthInstance).profile.obligations) ∧
    (∀ field, ((erase selectedSixthInstance).profile.obligations.fieldFormula field).eval
      (ProfileSyntax.contextInterpretation (ProfileTransferCases.coefficientBridge x) DualNumber.eps
        (PolynomialJets.derivativeAnswer x)) (ProfileSyntax.Environment.empty _) ↔
      (ProfileTransferCases.coefficientBridge x).FieldPasses DualNumber.eps
        (PolynomialJets.derivativeAnswer x) field) :=
  ⟨⟨readNineSlots _ _ _ _ selectedSixthTyping.roles⟩,
    restated_field_iff _ _ _ _ selectedSixthTyping.roles⟩

end SixBirdsSAU.Domain.AuditedErasureCases
