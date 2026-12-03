import SixBirdsSAU.Framework.RepresentationLogic

/-!
Submitted proof evidence is separate from the truth of mathematical conditions.
A missing field blocks validation of this submission without refuting its target.
-/

namespace SixBirdsSAU.Framework

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

structure SubmittedCertificate where
  evidence : (field : CertificateField) → Option (PLift (B.FieldPasses U a field))

def SubmittedCertificate.Validated (submission : SubmittedCertificate B U a) : Prop :=
  ∀ field, (submission.evidence field).isSome = true

/-- Presence check for six already type-checked proof fields. -/
def SubmittedCertificate.validationGate (submission : SubmittedCertificate B U a) : Bool :=
  (submission.evidence .saturation).isSome && (submission.evidence .strictness).isSome &&
  (submission.evidence .nonDescent).isSome && (submission.evidence .descent).isSome &&
  (submission.evidence .resolution).isSome && (submission.evidence .audit).isSome

theorem validationGate_iff_validated (submission : SubmittedCertificate B U a) :
    submission.validationGate = true ↔ submission.Validated := by
  simp only [SubmittedCertificate.validationGate, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨sat, strict⟩, nonDesc⟩, desc⟩, resolve⟩, audit⟩ field
    cases field
    · exact sat
    · exact strict
    · exact nonDesc
    · exact desc
    · exact resolve
    · exact audit
  · intro checks
    exact ⟨⟨⟨⟨⟨checks .saturation, checks .strictness⟩, checks .nonDescent⟩,
      checks .descent⟩, checks .resolution⟩, checks .audit⟩

def SubmittedCertificate.Missing (submission : SubmittedCertificate B U a)
    (field : CertificateField) : Prop :=
  submission.evidence field = none

theorem submitted_validated_implies_fields (submission : SubmittedCertificate B U a)
    (validated : submission.Validated) : B.AllFieldsPass U a := by
  intro field
  have checked := validated field
  cases h : submission.evidence field with
  | none => simp [h] at checked
  | some proof => exact proof.down

theorem submitted_validated_implies_certificate (submission : SubmittedCertificate B U a)
    (validated : submission.Validated) : RepresentationSAU B U a := by
  apply (representation_iff_all_fields B U a).mpr
  exact submitted_validated_implies_fields B U a submission validated

def RepresentationProofPackage.submission (W : RepresentationProofPackage B U a) :
    SubmittedCertificate B U a where
  evidence := fun field => some ⟨RepresentationProofPackage.allFieldsPass B U a W field⟩

theorem proof_package_submission_validated (W : RepresentationProofPackage B U a) :
    W.submission.Validated := by
  intro field
  rfl

theorem missing_blocks_validation (submission : SubmittedCertificate B U a)
    (field : CertificateField) (missing : SubmittedCertificate.Missing B U a submission field) : ¬ submission.Validated := by
  intro validated
  have checked := validated field
  change submission.evidence field = none at missing
  simp [missing] at checked

def emptySubmission : SubmittedCertificate B U a where
  evidence := fun _ => none

/-- A true certificate can coexist with an invalid empty submission. -/
theorem missing_evidence_does_not_refute_truth (W : RepresentationProofPackage B U a) :
    RepresentationSAU B U a ∧ ¬ (emptySubmission B U a).Validated := by
  refine ⟨⟨W⟩, ?_⟩
  apply missing_blocks_validation B U a (emptySubmission B U a) .saturation
  rfl

theorem submission_gate_sound (submission : SubmittedCertificate B U a)
    (gatePass : submission.validationGate = true) : RepresentationSAU B U a := by
  apply submitted_validated_implies_certificate B U a submission
  exact (validationGate_iff_validated B U a submission).mp gatePass

/-- Validation of this submission retains the evidence check in addition to
the truth-valued empty-defect condition. True fields alone do not validate it.
-/
theorem submitted_acceptance_boundary (submission : SubmittedCertificate B U a) :
    submission.validationGate = true ↔
      (∀ field, ¬ B.Failed U a field) ∧ submission.Validated := by
  constructor
  · intro gatePass
    have validated := (validationGate_iff_validated B U a submission).mp gatePass
    have fields := submitted_validated_implies_fields B U a submission validated
    refine ⟨?_, validated⟩
    intro field failed
    exact failed (fields field)
  · rintro ⟨_, validated⟩
    exact (validationGate_iff_validated B U a submission).mpr validated

theorem empty_submission_gate_fails : (emptySubmission B U a).validationGate = false := by
  rfl

end SixBirdsSAU.Framework
