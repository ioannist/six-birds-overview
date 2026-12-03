import SixBirdsSAU.Framework.CounterfeitPatterns
import SixBirdsSAU.Framework.NativePromotionBridge

/-!
Finite diagnostics for the same raw mathematical instance and submitted proofs.
Truth failures and absent proof fields have different lists. Status readouts
name their subject: submitted usefulness, a lower claim, interface strictness,
or source provenance. All instrument policies and additional native audits are
retained. These are logical readouts of declared checks, not a decision procedure
for arbitrary mathematics or an identification of external canonical statuses.
-/
noncomputable section
namespace SixBirdsSAU.Framework.FailureClassification
open DeclaredInstrumentJudgment

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

def failedFields : List CertificateField := by
  classical
  exact InstrumentLicensing.declaredFields.filter (fun f => decide (B.Failed U a f))

def missingFields (submission : SubmittedCertificate B U a) : List CertificateField :=
  InstrumentLicensing.declaredFields.filter (fun f => !(submission.evidence f).isSome)

theorem mem_failed_fields (field : CertificateField) :
    field ∈ failedFields B U a ↔ B.Failed U a field := by
  classical
  simp [failedFields, InstrumentLicensing.every_field_declared]

theorem mem_missing_fields (submission : SubmittedCertificate B U a) (field : CertificateField) :
    field ∈ missingFields B U a submission ↔ submission.evidence field = none := by
  simp only [missingFields, List.mem_filter, InstrumentLicensing.every_field_declared, true_and]
  cases submission.evidence field <;> simp

theorem failure_forces_missing (submission : SubmittedCertificate B U a) (field : CertificateField)
    (failed : B.Failed U a field) : submission.evidence field = none := by
  cases h : submission.evidence field with
  | none => rfl
  | some proof => exact False.elim (failed proof.down)

theorem failures_subset_missing (submission : SubmittedCertificate B U a) :
    ∀ field ∈ failedFields B U a, field ∈ missingFields B U a submission := by
  intro field failed
  exact (mem_missing_fields B U a submission field).mpr
    (failure_forces_missing B U a submission field ((mem_failed_fields B U a field).mp failed))

theorem failed_fields_empty_iff : failedFields B U a = [] ↔ RepresentationSAU B U a := by
  classical
  rw [representation_acceptance_boundary]
  constructor
  · intro empty field failed
    have member := (mem_failed_fields B U a field).mpr failed
    rw [empty] at member
    exact List.not_mem_nil member
  · intro passes
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro field member
    exact passes field ((mem_failed_fields B U a field).mp member)

theorem missing_fields_empty_iff (submission : SubmittedCertificate B U a) :
    missingFields B U a submission = [] ↔ submission.Validated := by
  constructor
  · intro empty field
    cases h : submission.evidence field with
    | none =>
      have member := (mem_missing_fields B U a submission field).mpr h
      rw [empty] at member
      exact False.elim (List.not_mem_nil member)
    | some _ => rfl
  · intro validated
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro field member
    exact missing_blocks_validation B U a submission field
      ((mem_missing_fields B U a submission field).mp member) validated

variable (Γ : Scope B) (I : InstrumentFor B) (extra : Prop)
variable (submission : SubmittedCertificate B U a)

/-- Additional native package audits and compared-state obligations stay explicit. -/
def acceptedSubmission : Prop :=
  submission.Validated ∧
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧ extra

/-- Rejection is blocked unless this instrument marks the usefulness subject outside.
Accepted checks have priority, preserving the existing declared acceptance relation. -/
def utilityStatus : PaperClaimStatus := by
  classical
  exact if acceptedSubmission B U a Γ I extra submission then .accepted
    else if I.vis .useful = .outside then .outsideScope else .blocked

theorem utility_accepted_iff :
    utilityStatus B U a Γ I extra submission = .accepted ↔
      acceptedSubmission B U a Γ I extra submission := by
  classical
  by_cases accepted : acceptedSubmission B U a Γ I extra submission
  · simp [utilityStatus, accepted]
  · by_cases outside : I.vis .useful = .outside <;> simp [utilityStatus, accepted, outside]

theorem rejected_utility_status (rejected : ¬ acceptedSubmission B U a Γ I extra submission) :
    utilityStatus B U a Γ I extra submission = .blocked ∨
      utilityStatus B U a Γ I extra submission = .outsideScope := by
  classical
  by_cases outside : I.vis .useful = .outside
  · exact Or.inr (by simp [utilityStatus, rejected, outside])
  · exact Or.inl (by simp [utilityStatus, rejected, outside])

theorem failed_field_classification (field : CertificateField) (failed : B.Failed U a field) :
    submission.evidence field = none ∧
    ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧
    (utilityStatus B U a Γ I extra submission = .blocked ∨
      utilityStatus B U a Γ I extra submission = .outsideScope) := by
  have rejected := DeclaredInstrumentJudgment.failed_field_blocks B U a Γ I field failed
  exact ⟨failure_forces_missing B U a submission field failed, rejected,
    rejected_utility_status B U a Γ I extra submission (fun accepted => rejected accepted.2.1)⟩

def interfaceStatus : PaperPromotionStatus := by
  classical
  exact if Strict B.oldView B.newView then .strict else .nonStrict

def smuggling : Prop := ∃ source, B.usedSources U a source ∧ ¬ B.declaredSources source

/-- This readout gives provenance defects priority; interfaceStatus remains separate. -/
def provenanceStatus : PaperPromotionStatus := by
  classical
  exact if smuggling B U a then .smuggled else interfaceStatus B

theorem interface_nonstrict_iff : interfaceStatus B = .nonStrict ↔ ¬ Strict B.oldView B.newView := by
  classical
  by_cases strict : Strict B.oldView B.newView <;> simp [interfaceStatus, strict]

theorem provenance_smuggled_iff : provenanceStatus B U a = .smuggled ↔ smuggling B U a := by
  classical
  by_cases smuggled : smuggling B U a
  · simp [provenanceStatus, smuggled]
  · by_cases strict : Strict B.oldView B.newView <;>
      simp [provenanceStatus, smuggled, interfaceStatus, strict]

/-- A general unavailability readout, distinct from usefulness. For exact
suppressed-content overreading with a visibility ledger, use
ResidualDiagnostics.contentStatus instead. -/
def leafStatus (content : B.Claim) : PaperClaimStatus := by
  classical
  exact if B.claimed U a content ∧ ¬ B.available content then .overread
    else if Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower content)
        PaperClaimStatus.accepted then .accepted
    else if I.vis (.lower content) = .outside then .outsideScope else .blocked

theorem leaf_overread_iff (content : B.Claim) :
    leafStatus B U a Γ I content = .overread ↔ B.claimed U a content ∧ ¬ B.available content := by
  classical
  by_cases overread : B.claimed U a content ∧ ¬ B.available content
  · simp [leafStatus, overread]
  · by_cases licensed : Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower content)
        PaperClaimStatus.accepted
    · simp [leafStatus, overread, licensed]
    · by_cases outside : I.vis (.lower content) = .outside <;>
        simp [leafStatus, overread, licensed, outside]

/-- These legacy truth aggregates use whole-audit failure and general
unavailability. ResidualDiagnostics supplies the finer component rules. -/
def tagPasses (tag : DiagnosticTag) : Prop :=
  match tag with
  | .accepted => acceptedSubmission B U a Γ I extra submission
  | _ => B.Diagnosis U a (utilityStatus B U a Γ I extra submission) tag

def allTags : List DiagnosticTag :=
  [.accepted, .convenient, .nonStrict, .notHidden, .unreturned, .irrelevant,
    .failedAudit, .smuggled, .overread]

def tags : List DiagnosticTag := by
  classical
  exact allTags.filter (fun tag => decide (tagPasses B U a Γ I extra submission tag))

theorem tags_nodup : (tags B U a Γ I extra submission).Nodup := by
  classical
  exact (by decide : allTags.Nodup).filter _

theorem mem_tags (tag : DiagnosticTag) :
    tag ∈ tags B U a Γ I extra submission ↔ tagPasses B U a Γ I extra submission tag := by
  classical
  have declared : tag ∈ allTags := by cases tag <;> simp [allTags]
  simp [tags, declared]

theorem accepted_tag_iff : .accepted ∈ tags B U a Γ I extra submission ↔
    submission.Validated ∧
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧ extra :=
  mem_tags B U a Γ I extra submission .accepted

theorem nonaccepted_tag_failed (tag : DiagnosticTag) (notAccepted : tag ≠ .accepted)
    (member : tag ∈ tags B U a Γ I extra submission) : ∃ field, B.Failed U a field := by
  have passes := (mem_tags B U a Γ I extra submission tag).mp member
  have diagnosed : B.Diagnosis U a (utilityStatus B U a Γ I extra submission) tag := by
    cases tag <;> try exact passes
    exact False.elim (notAccepted rfl)
  exact (diagnostic_soundness B U a _ tag diagnosed).2 notAccepted

/-- All six consequences are derived, with the mathematical status subject explicit. -/
theorem failure_classifier :
    (∀ field, B.Failed U a field →
      ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted) ∧
    (¬ ProfileSaturated P p →
      (∃ candidate, CandidatePasses P p candidate) ∧
      .convenient ∈ tags B U a Γ I extra submission ∧
      utilityStatus B U a Γ I extra submission ≠ .accepted) ∧
    (¬ Strict B.oldView B.newView → interfaceStatus B = .nonStrict ∧
      .nonStrict ∈ tags B U a Γ I extra submission) ∧
    (¬ (¬ B.lowerRepresentable U) → B.lowerRepresentable U ∧
      .notHidden ∈ tags B U a Γ I extra submission) ∧
    (¬ B.AuditedReturn U a → .unreturned ∈ tags B U a Γ I extra submission) ∧
    (¬ ProfileAcceptedAnswer P p a → .irrelevant ∈ tags B U a Γ I extra submission) ∧
    (¬ B.AuditPasses U a →
      .failedAudit ∈ tags B U a Γ I extra submission ∧
      (utilityStatus B U a Γ I extra submission = .blocked ∨
        utilityStatus B U a Γ I extra submission = .outsideScope)) ∧
    (smuggling B U a → provenanceStatus B U a = .smuggled ∧
      .smuggled ∈ tags B U a Γ I extra submission) := by
  classical
  refine ⟨fun field failed => (failed_field_classification B U a Γ I extra submission field failed).2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro failed
    refine ⟨(representation_no_saturation B U a failed).1,
      (mem_tags B U a Γ I extra submission .convenient).mpr failed, ?_⟩
    intro accepted
    have checked := (utility_accepted_iff B U a Γ I extra submission).mp accepted
    exact (DeclaredInstrumentJudgment.failed_field_blocks B U a Γ I .saturation failed) checked.2.1
  · intro failed
    exact ⟨(interface_nonstrict_iff B).mpr failed,
      (mem_tags B U a Γ I extra submission .nonStrict).mpr failed⟩
  · intro failed
    exact ⟨Classical.not_not.mp failed, (mem_tags B U a Γ I extra submission .notHidden).mpr failed⟩
  · intro failed
    exact (mem_tags B U a Γ I extra submission .unreturned).mpr failed
  · intro failed
    exact (mem_tags B U a Γ I extra submission .irrelevant).mpr failed
  · intro failed
    exact ⟨(mem_tags B U a Γ I extra submission .failedAudit).mpr failed,
      (failed_field_classification B U a Γ I extra submission .audit failed).2.2⟩
  · intro smuggled
    exact ⟨(provenance_smuggled_iff B U a).mpr smuggled,
      (mem_tags B U a Γ I extra submission .smuggled).mpr smuggled⟩

namespace Native
open NativePromotionBridge NativeTheoryJudgment
variable {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
variable {E : SignatureSyntax.ErasedProfile} {N : Package F Γ₀ E}
variable (C : Raw N) (D : Declaration N)

def extraChecks : Prop := N.native.packageAudits D.states ∧ comparisonsDeclared C.instance D.states

def status : PaperClaimStatus :=
  utilityStatus N.bridge C.promoted C.answer D.scope D.instrument (extraChecks C D) C.submission

def diagnosticTags : List DiagnosticTag :=
  tags N.bridge C.promoted C.answer D.scope D.instrument (extraChecks C D) C.submission

/-- Failure reasons of native submission checks, separate from mathematical tags. -/
inductive CheckFailure where
  | missing (field : CertificateField)
  | fieldPolicy (field : CertificateField)
  | usefulPolicy
  | packageAudit
  | comparisonLedger
  deriving DecidableEq, Repr

def checkFailed (check : CheckFailure) : Prop :=
  match check with
  | .missing field => C.submission.evidence field = none
  | .fieldPolicy field =>
      ¬ (field ∈ D.scope.ledger.fields ∧ D.instrument.Checks C.promoted D.scope (.field field))
  | .usefulPolicy => ¬ D.instrument.Checks C.promoted D.scope .useful
  | .packageAudit => ¬ N.native.packageAudits D.states
  | .comparisonLedger => ¬ comparisonsDeclared C.instance D.states

theorem not_validated_iff_check_failure : ¬ C.Validated D ↔ ∃ check, checkFailed C D check := by
  classical
  constructor
  · intro rejected
    apply Classical.byContradiction
    intro noFailure
    apply rejected
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro field
      cases h : C.submission.evidence field with
      | none => exact False.elim (noFailure ⟨.missing field, h⟩)
      | some _ => rfl
    · intro field
      exact Classical.byContradiction (fun failed => noFailure ⟨.fieldPolicy field, failed⟩)
    · exact Classical.byContradiction (fun failed => noFailure ⟨.usefulPolicy, failed⟩)
    · exact Classical.byContradiction (fun failed => noFailure ⟨.packageAudit, failed⟩)
    · exact Classical.byContradiction (fun failed => noFailure ⟨.comparisonLedger, failed⟩)
  · rintro ⟨check, failed⟩ validated
    cases check with
    | missing field =>
      have checked := validated.1 field
      change C.submission.evidence field = none at failed
      simp [failed] at checked
    | fieldPolicy field => exact failed (validated.2.1.1 field)
    | usefulPolicy => exact failed validated.2.1.2
    | packageAudit => exact failed validated.2.2.1
    | comparisonLedger => exact failed validated.2.2.2

theorem accepted_iff_validated : status C D = .accepted ↔ C.Validated D := by
  rw [status, utility_accepted_iff]
  constructor
  · rintro ⟨submitted, licensed, audits, comparisons⟩
    refine ⟨submitted, ?_, audits, comparisons⟩
    exact ⟨fun field => ⟨(licensed.1.2.1 field).1, (licensed.1.2.1 field).2.2⟩,
      licensed.1.2.2⟩
  · rintro ⟨submitted, ready, audits, comparisons⟩
    have fields := submitted_validated_implies_fields _ _ _ C.submission submitted
    refine ⟨submitted, ⟨⟨rfl, ?_, ready.2⟩, rfl⟩, audits, comparisons⟩
    intro field
    exact ⟨(ready.1 field).1, fields field, (ready.1 field).2⟩

theorem accepted_iff_native_claim : status C D = .accepted ↔
    Claims (NativeTheoryJudgment.context C.instance N.native D.states D.instrument)
      D.scope N.native.transition (nativeInstrument N.native D.instrument)
      .useful PaperClaimStatus.accepted :=
  (accepted_iff_validated C D).trans (useful_iff_validated C D).symm

theorem accepted_tag_iff_validated : .accepted ∈ diagnosticTags C D ↔ C.Validated D := by
  change .accepted ∈ tags N.bridge C.promoted C.answer D.scope D.instrument (extraChecks C D) C.submission ↔ _
  rw [accepted_tag_iff]
  exact (utility_accepted_iff _ _ _ _ _ _ _).symm.trans (accepted_iff_validated C D)

theorem not_accepted_iff_check_failure : status C D ≠ .accepted ↔ ∃ check, checkFailed C D check :=
  (not_congr (accepted_iff_validated C D)).trans (not_validated_iff_check_failure C D)

theorem accepted_lower_answer (accepted : status C D = .accepted) :
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted :=
  validated_lower_answer C D ((accepted_iff_validated C D).mp accepted)

theorem failed_field_blocks (field : CertificateField) (failed : N.bridge.Failed C.promoted C.answer field) :
    status C D = .blocked ∨ status C D = .outsideScope :=
  (failed_field_classification _ _ _ D.scope D.instrument (extraChecks C D) C.submission field failed).2.2

end Native
end SixBirdsSAU.Framework.FailureClassification
