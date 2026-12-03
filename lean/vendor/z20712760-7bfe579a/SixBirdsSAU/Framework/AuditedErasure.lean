import SixBirdsSAU.Framework.SignatureRelabelling

/-!
Audited erasure retains the actual nine-role checklist of an individual raw
instance. Its typing map checks the selected constructor at the selected input;
it does not require a law for a whole material family. Target obligations are
restated in the target's original context. Source proofs do not fill a target
submission, even when all target mathematical obligations are true.
-/

namespace SixBirdsSAU.Framework.AuditedErasure

open SignatureSyntax SignaturePresentation

universe u lt li prob cand ans defect src state old new str expr claim

/-- Typing of one selected instance. No certificate, truth flag, family-wide
constructor law or external acceptance judgment is part of this map. -/
structure SelectedTyping {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (E : ErasedProfile) where
  interpretation : Interpretation.{u} E.signature
  structureEquiv : B.Structure ≃ E.profile.expression.structureType.denote interpretation.carriers
  expressionEquiv : B.Expression ≃ E.profile.expression.expressionType.denote interpretation.carriers
  selected : E.profile.expression.program.eval interpretation (Environment.empty interpretation)
    (structureEquiv U) = expressionEquiv (B.expression U)
  roles : E.profile.obligations = ProfileSyntax.representationSkeleton

def SelectedTyping.instance {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {E : ErasedProfile}
    (R : SelectedTyping B U E) : Instance E.profile :=
  ⟨R.interpretation, R.structureEquiv U⟩

def SelectedTyping.decodedExpression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {E : ErasedProfile}
    (R : SelectedTyping B U E) : B.Expression :=
  R.expressionEquiv.symm
    (E.profile.expression.program.eval R.interpretation (Environment.empty R.interpretation)
      (R.structureEquiv U))

theorem SelectedTyping.decoded_expression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {E : ErasedProfile}
    (R : SelectedTyping B U E) : R.decodedExpression = B.expression U := by
  unfold decodedExpression
  rw [R.selected]
  exact R.expressionEquiv.symm_apply_apply _

def selectedTypingOfRealization {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {Sig : Signature} {Q : SignatureSyntax.Profile Sig}
    (R : Realization B Q) (U : B.Structure)
    (roles : Q.obligations = ProfileSyntax.representationSkeleton) :
    SelectedTyping B U ⟨Sig, Q⟩ :=
  ⟨R.interpretation, R.structureEquiv, R.expressionEquiv, R.evaluates U, roles⟩

/-- A dependent raw instance at one problem and selected promoted input.
The optional evidence has the original target types and is kept separately. -/
structure RawInstance (E : ErasedProfile) where
  profile : LowerProblemProfile
  problem : profile.Problem
  bridge : RepresentationContext profile problem
  promoted : bridge.Structure
  answer : Ans0 profile problem
  typing : SelectedTyping.{u} bridge promoted E
  submission : SubmittedCertificate bridge promoted answer

def RawInstance.Validated {E : ErasedProfile} (C : RawInstance E) : Prop := C.submission.Validated

def erase {E : ErasedProfile} (_C : RawInstance E) : ErasedProfile := E

def ProfileEquivalent {E F : ErasedProfile} (C : RawInstance.{u} E) (D : RawInstance.{u} F) : Prop :=
  ErasedEquivalent.{u} (erase C) (erase D)

theorem profile_equivalent_refl {E : ErasedProfile} (C : RawInstance.{u} E) :
    ProfileEquivalent C C := erased_equivalent_refl _

theorem profile_equivalent_symm {E F : ErasedProfile} {C : RawInstance.{u} E} {D : RawInstance.{u} F}
    (h : ProfileEquivalent C D) : ProfileEquivalent D C := erased_equivalent_symm h

theorem profile_equivalent_trans {E F G : ErasedProfile}
    {C : RawInstance.{u} E} {D : RawInstance.{u} F} {H : RawInstance.{u} G}
    (h : ProfileEquivalent C D) (k : ProfileEquivalent D H) : ProfileEquivalent C H :=
  erased_equivalent_trans h k

def RawInstance.fromCandidate {Sig : Signature} (C : Candidate Sig) : RawInstance (eraseCandidate C) :=
  ⟨C.schema.profile C.raw.material, C.schema.problem C.raw.material,
    C.schema.bridge C.raw.material, C.schema.promoted C.raw.material,
    C.schema.answer C.raw.material,
    selectedTypingOfRealization (C.typing.realizations C.raw.material)
      (C.schema.promoted C.raw.material) C.typing.obligationSyntax, C.raw.submission⟩

theorem candidate_validation_iff {Sig : Signature} (C : Candidate Sig) :
    (RawInstance.fromCandidate C).Validated ↔ C.raw.Validated := Iff.rfl

variable {P : LowerProblemProfile.{lt, li, prob, cand, ans, defect}} {p : P.Problem}
variable (B : RepresentationContext.{src, state, lt, li, prob, cand, ans, defect,
  old, new, str, expr, claim} P p) (U : B.Structure) (answer : Ans0 P p)

def restatement (E : ErasedProfile) : ProfileSyntax.Instance E.profile.obligations :=
  ⟨ProfileSyntax.contextInterpretation B U answer⟩

/-- Each retained source slot is connected to the actual original target datum.
These are derived reading laws, not arbitrary propositions stored by a caller. -/
structure NineSlots (S : ProfileSyntax.Skeleton) where
  problemType : S.problem.denote (ProfileSyntax.contextCarriers B) ≃ P.Problem
  problemValue : (ProfileSyntax.contextInterpretation B U answer).parameters .problem = ULift.up p
  saturation : S.saturation.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔ ProfileSaturated P p
  strictness : S.strictness.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔ Strict B.oldView B.newView
  hidden : ∀ v : B.Structure, S.hidden.condition.eval (ProfileSyntax.contextInterpretation B U answer)
    ((ProfileSyntax.Environment.empty _).extend (t := .atom .structure) (ULift.up v)) ↔
      ¬ B.lowerRepresentable v
  expression : S.expression.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) = ULift.up (B.expression U)
  descent : S.descent.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔ B.AuditedReturn U answer
  resolution : S.resolution.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔ ProfileAcceptedAnswer P p answer
  audit : S.audit.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔ B.AuditPasses U answer
  nonclaim : S.nonclaim.eval (ProfileSyntax.contextInterpretation B U answer)
    (ProfileSyntax.Environment.empty _) ↔
      P.lowerNonclaims p answer ∧ NoOverreading B.permitted (B.claimed U answer)

def readNineSlots (S : ProfileSyntax.Skeleton) (roles : S = ProfileSyntax.representationSkeleton) :
    NineSlots B U answer S where
  problemType := by
    rw [roles]
    exact Equiv.ulift
  problemValue := rfl
  saturation := by rw [roles]; exact ProfileSyntax.context_saturation_eval B U answer
  strictness := by rw [roles]; exact ProfileSyntax.context_strictness_eval B U answer
  hidden := by rw [roles]; exact ProfileSyntax.context_hidden_type_eval B U answer
  expression := by rw [roles]; exact ProfileSyntax.context_expression_eval B U answer
  descent := by rw [roles]; exact ProfileSyntax.context_descent_eval B U answer
  resolution := by rw [roles]; exact ProfileSyntax.context_resolution_eval B U answer
  audit := by rw [roles]; exact ProfileSyntax.context_audit_eval B U answer
  nonclaim := by rw [roles]; exact ProfileSyntax.context_nonclaim_eval B U answer

theorem restated_field_iff (E : ErasedProfile)
    (roles : E.profile.obligations = ProfileSyntax.representationSkeleton) (field : CertificateField) :
    (E.profile.obligations.fieldFormula field).eval (ProfileSyntax.contextInterpretation B U answer)
      (ProfileSyntax.Environment.empty _) ↔ B.FieldPasses U answer field := by
  rw [roles, ProfileSyntax.representation_field_formula]
  exact ProfileSyntax.context_obligation_eval B U answer field

theorem restated_validation_iff (E : ErasedProfile)
    (roles : E.profile.obligations = ProfileSyntax.representationSkeleton) :
    (restatement B U answer E).Validated ↔ RepresentationSAU B U answer := by
  rw [restatement, roles]
  exact ProfileSyntax.context_instance_validated_iff B U answer

theorem restated_nonclaim_from_validation (E : ErasedProfile)
    (roles : E.profile.obligations = ProfileSyntax.representationSkeleton)
    (checked : (restatement B U answer E).Validated) :
    E.profile.obligations.nonclaim.eval (ProfileSyntax.contextInterpretation B U answer)
      (ProfileSyntax.Environment.empty _) := by
  rw [roles]
  obtain ⟨W⟩ := (restated_validation_iff B U answer E roles).mp checked
  apply (ProfileSyntax.context_nonclaim_eval B U answer).mpr
  exact ⟨W.resolution.2.2.2.2, W.audit.2.2.2.2⟩

theorem selected_expression_same (E : ErasedProfile) (R : SelectedTyping B U E) :
    E.profile.obligations.expression.eval (ProfileSyntax.contextInterpretation B U answer)
      (ProfileSyntax.Environment.empty _) = ULift.up R.decodedExpression := by
  rw [R.decoded_expression, R.roles]
  exact ProfileSyntax.context_expression_eval B U answer

theorem selected_return_iff (E : ErasedProfile) (R : SelectedTyping B U E) :
    B.returns R.decodedExpression answer ↔ B.returns (B.expression U) answer := by
  rw [R.decoded_expression]

/-- The source proof verifies the source, while the erased syntax supplies a
checklist at every target context. The target side contains equivalences, never
assertions that target obligations are true. -/
theorem abstraction_as_audited_erasure {E : ErasedProfile} (C : RawInstance E)
    (checked : C.Validated) :
    erase C = E ∧
    (restatement C.bridge C.promoted C.answer E).Validated ∧
    C.bridge.returns C.typing.decodedExpression C.answer ∧
    (∀ field,
      ((erase C).profile.obligations.fieldFormula field).eval
        (ProfileSyntax.contextInterpretation B U answer) (ProfileSyntax.Environment.empty _) ↔
      B.FieldPasses U answer field) ∧
    Nonempty (NineSlots B U answer (erase C).profile.obligations) ∧
    ((restatement B U answer (erase C)).Validated ↔ RepresentationSAU B U answer) := by
  have source := submitted_validated_implies_certificate _ _ _ C.submission checked
  obtain ⟨W⟩ := source
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (restated_validation_iff _ _ _ E C.typing.roles).mpr ⟨W⟩
  · rw [C.typing.decoded_expression]
    exact W.auditedDescent.1
  · exact restated_field_iff B U answer E C.typing.roles
  · exact ⟨readNineSlots B U answer E.profile.obligations C.typing.roles⟩
  · exact restated_validation_iff B U answer E C.typing.roles

/-- A new target's selected program is linked to its own constructor. Both raw
submissions retain their original dependent types; the source contributes no
evidence to the target. -/
theorem instance_erasure_restatement {E : ErasedProfile} (source target : RawInstance E)
    (checked : source.Validated) :
    erase source = erase target ∧
    (restatement source.bridge source.promoted source.answer E).Validated ∧
    Nonempty (NineSlots target.bridge target.promoted target.answer E.profile.obligations) ∧
    target.typing.decodedExpression = target.bridge.expression target.promoted ∧
    (∀ field, (E.profile.obligations.fieldFormula field).eval
      (ProfileSyntax.contextInterpretation target.bridge target.promoted target.answer)
        (ProfileSyntax.Environment.empty _) ↔
      target.bridge.FieldPasses target.promoted target.answer field) ∧
    ((ProfileSyntax.encodeSubmission target.bridge target.promoted target.answer
      target.submission).Validated ↔ target.Validated) := by
  have sourceValidity := submitted_validated_implies_certificate _ _ _ source.submission checked
  refine ⟨rfl, ?_, ?_, target.typing.decoded_expression, ?_, ?_⟩
  · exact (restated_validation_iff _ _ _ E source.typing.roles).mpr sourceValidity
  · exact ⟨readNineSlots _ _ _ _ target.typing.roles⟩
  · exact restated_field_iff _ _ _ E target.typing.roles
  · exact ProfileSyntax.encoded_submission_validated_iff _ _ _ _

theorem erased_submission_presence {E : ErasedProfile} (C : RawInstance E) (field : CertificateField) :
    ((ProfileSyntax.encodeSubmission C.bridge C.promoted C.answer C.submission).evidence field).isSome =
      (C.submission.evidence field).isSome :=
  ProfileSyntax.encoded_evidence_presence _ _ _ _ field

theorem target_failure_blocks {E : ErasedProfile} (C : RawInstance E)
    (field : CertificateField) (failure : ¬ C.bridge.FieldPasses C.promoted C.answer field) :
    ¬ (restatement C.bridge C.promoted C.answer (erase C)).Validated := by
  intro validated
  exact failure ((restated_field_iff _ _ _ E C.typing.roles field).mp (validated field))

theorem empty_target_submission_blocks {E : ErasedProfile} (C : RawInstance E) :
    ¬ (ProfileSyntax.encodeSubmission C.bridge C.promoted C.answer
      (emptySubmission _ _ _)).Validated :=
  ProfileSyntax.empty_submission_unvalidated _ _ _

theorem target_validation_yields_nonclaim {E : ErasedProfile} (C : RawInstance E)
    (checked : C.Validated) :
    E.profile.obligations.nonclaim.eval (ProfileSyntax.contextInterpretation C.bridge C.promoted C.answer)
      (ProfileSyntax.Environment.empty _) := by
  apply restated_nonclaim_from_validation _ _ _ E C.typing.roles
  exact (restated_validation_iff _ _ _ E C.typing.roles).mpr
    (submitted_validated_implies_certificate _ _ _ C.submission checked)

end SixBirdsSAU.Framework.AuditedErasure
