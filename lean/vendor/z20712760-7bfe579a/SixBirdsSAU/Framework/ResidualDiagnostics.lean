import SixBirdsSAU.Framework.FailureClassification
import SixBirdsSAU.Framework.AuditResiduals

/-!
Diagnostics for the actual components of the typed audit union. Core/gate
failure and suppressed-content overreading have their own exact predicates.
The undeclared-source slice remains explicitly scoped: the other source-scope
violations in the paper still need their actual policies. Status readouts name
the submitted usefulness or lower-content subject, without asserting external
canonical recognition.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ResidualDiagnostics
open DeclaredInstrumentJudgment

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)
variable (L : AuditResiduals.Ledger B U a)
variable (Γ : Scope B) (I : InstrumentFor B) (extra : Prop)
variable (submission : SubmittedCertificate B U a)

def overread : Prop := ∃ c, L.audit.OverreadingDefect (L.claims c)

def coreFailure : Prop :=
  AuditResiduals.Record.core ∈ AuditResiduals.auditField B U a L

def tagPasses : DiagnosticTag → Prop
  | .accepted => FailureClassification.acceptedSubmission B U a Γ I extra submission
  | .convenient => B.Failed U a .saturation
  | .nonStrict => B.Failed U a .strictness
  | .notHidden => B.Failed U a .nonDescent
  | .unreturned => B.Failed U a .descent
  | .irrelevant => B.Failed U a .resolution
  | .failedAudit => coreFailure B U a L
  | .smuggled => FailureClassification.smuggling B U a
  | .overread => overread B U a L

def tags : List DiagnosticTag := by
  classical
  exact FailureClassification.allTags.filter (fun t => decide (tagPasses B U a L Γ I extra submission t))

theorem tags_nodup : (tags B U a L Γ I extra submission).Nodup :=
  (by decide : FailureClassification.allTags.Nodup).filter _

theorem mem_tags (t : DiagnosticTag) :
    t ∈ tags B U a L Γ I extra submission ↔ tagPasses B U a L Γ I extra submission t := by
  have declared : t ∈ FailureClassification.allTags := by
    cases t <;> simp [FailureClassification.allTags]
  simp [tags, declared]

theorem overread_tag_iff : .overread ∈ tags B U a L Γ I extra submission ↔
    ∃ c, AuditResiduals.Record.overread c ∈ AuditResiduals.auditField B U a L := by
  simp only [mem_tags, tagPasses, overread, AuditResiduals.overread_mem]

theorem failed_audit_tag_iff : .failedAudit ∈ tags B U a L Γ I extra submission ↔
    (∃ issue, issue ∈ AuditResiduals.coreDefect B U a L) ∨ B.gate U a ≠ .pass := by
  simp only [mem_tags, tagPasses, coreFailure, AuditResiduals.core_mem]

theorem smuggled_tag_iff : .smuggled ∈ tags B U a L Γ I extra submission ↔
    ∃ s, AuditResiduals.Record.undeclaredSource s ∈ AuditResiduals.auditField B U a L := by
  simp only [mem_tags, tagPasses, FailureClassification.smuggling, AuditResiduals.source_mem]

theorem accepted_tag_iff : .accepted ∈ tags B U a L Γ I extra submission ↔
    submission.Validated ∧
      Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧
      extra := mem_tags B U a L Γ I extra submission .accepted

theorem accepted_tag_iff_usefulness_status : .accepted ∈ tags B U a L Γ I extra submission ↔
    FailureClassification.utilityStatus B U a Γ I extra submission = .accepted := by
  rw [mem_tags, FailureClassification.utility_accepted_iff]
  rfl

theorem accepted_tag_sound (accepted : .accepted ∈ tags B U a L Γ I extra submission) :
    AuditResiduals.vectorEmpty B U a L ∧ submission.Validated ∧
      Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧
      FailureClassification.utilityStatus B U a Γ I extra submission = .accepted := by
  obtain ⟨validated, licensed, _⟩ := (accepted_tag_iff B U a L Γ I extra submission).mp accepted
  exact ⟨(AuditResiduals.vector_empty_iff B U a L).mpr
    (submitted_validated_implies_certificate B U a submission validated), validated, licensed,
    (accepted_tag_iff_usefulness_status B U a L Γ I extra submission).mp accepted⟩

theorem audit_tag_has_record (bad :
    .failedAudit ∈ tags B U a L Γ I extra submission ∨
    .smuggled ∈ tags B U a L Γ I extra submission ∨
    .overread ∈ tags B U a L Γ I extra submission) :
    ∃ r, r ∈ AuditResiduals.auditField B U a L := by
  rcases bad with core | source | visibility
  · exact ⟨.core, (mem_tags B U a L Γ I extra submission .failedAudit).mp core⟩
  · obtain ⟨s, bad⟩ := (smuggled_tag_iff B U a L Γ I extra submission).mp source
    exact ⟨.undeclaredSource s, bad⟩
  · obtain ⟨c, bad⟩ := (overread_tag_iff B U a L Γ I extra submission).mp visibility
    exact ⟨.overread c, bad⟩

/-- Any audit failure yields a tag for an actual subcomponent, while one
subcomponent need not force either of the other two diagnostic tags. -/
theorem audit_failure_iff_tags : (¬ B.AuditPasses U a) ↔
    .failedAudit ∈ tags B U a L Γ I extra submission ∨
    .smuggled ∈ tags B U a L Γ I extra submission ∨
    .overread ∈ tags B U a L Γ I extra submission := by
  constructor
  · intro failed
    have nonempty : ∃ r, r ∈ AuditResiduals.auditField B U a L := by
      classical
      by_contra empty
      apply failed
      apply (AuditResiduals.audit_empty_iff B U a L).mp
      exact Set.eq_empty_iff_forall_notMem.mpr (by simpa using empty)
    obtain ⟨r, bad⟩ := nonempty
    cases r with
    | overread c =>
      exact Or.inr (Or.inr ((overread_tag_iff B U a L Γ I extra submission).mpr ⟨c, bad⟩))
    | undeclaredSource s =>
      exact Or.inr (Or.inl ((smuggled_tag_iff B U a L Γ I extra submission).mpr ⟨s, bad⟩))
    | core => exact Or.inl ((mem_tags B U a L Γ I extra submission .failedAudit).mpr bad)
  · intro tag passed
    obtain ⟨r, bad⟩ := audit_tag_has_record B U a L Γ I extra submission tag
    have empty := (AuditResiduals.audit_empty_iff B U a L).mpr passed
    simp [empty] at bad

theorem nonaccepted_tag_failed (t : DiagnosticTag) (different : t ≠ .accepted)
    (member : t ∈ tags B U a L Γ I extra submission) : ∃ f, B.Failed U a f := by
  have actual := (mem_tags B U a L Γ I extra submission t).mp member
  cases t with
  | accepted => exact False.elim (different rfl)
  | convenient => exact ⟨.saturation, actual⟩
  | nonStrict => exact ⟨.strictness, actual⟩
  | notHidden => exact ⟨.nonDescent, actual⟩
  | unreturned => exact ⟨.descent, actual⟩
  | irrelevant => exact ⟨.resolution, actual⟩
  | failedAudit => exact ⟨.audit, (audit_failure_iff_tags B U a L Γ I extra submission).mpr (Or.inl member)⟩
  | smuggled => exact ⟨.audit, (audit_failure_iff_tags B U a L Γ I extra submission).mpr (Or.inr (Or.inl member))⟩
  | overread => exact ⟨.audit, (audit_failure_iff_tags B U a L Γ I extra submission).mpr (Or.inr (Or.inr member))⟩

theorem failed_field_has_diagnostic (f : CertificateField) (failed : B.Failed U a f) :
    ∃ t, t ≠ .accepted ∧ t ∈ tags B U a L Γ I extra submission := by
  cases f with
  | saturation => exact ⟨.convenient, by decide, (mem_tags _ _ _ _ _ _ _ _ _).mpr failed⟩
  | strictness => exact ⟨.nonStrict, by decide, (mem_tags _ _ _ _ _ _ _ _ _).mpr failed⟩
  | nonDescent => exact ⟨.notHidden, by decide, (mem_tags _ _ _ _ _ _ _ _ _).mpr failed⟩
  | descent => exact ⟨.unreturned, by decide, (mem_tags _ _ _ _ _ _ _ _ _).mpr failed⟩
  | resolution => exact ⟨.irrelevant, by decide, (mem_tags _ _ _ _ _ _ _ _ _).mpr failed⟩
  | audit =>
    rcases (audit_failure_iff_tags B U a L Γ I extra submission).mp failed with core | source | visibility
    · exact ⟨.failedAudit, by decide, core⟩
    · exact ⟨.smuggled, by decide, source⟩
    · exact ⟨.overread, by decide, visibility⟩

/-- Mathematical diagnostics are complete independently of proof submission
presence. Missing proofs can coexist with no false-field diagnostic. -/
theorem no_failure_tags_iff :
    (∀ t, t ≠ .accepted → t ∉ tags B U a L Γ I extra submission) ↔ RepresentationSAU B U a := by
  constructor
  · intro none
    apply (representation_acceptance_boundary B U a).mpr
    intro f failed
    obtain ⟨t, different, member⟩ := failed_field_has_diagnostic B U a L Γ I extra submission f failed
    exact none t different member
  · intro certificate t different member
    obtain ⟨f, failed⟩ := nonaccepted_tag_failed B U a L Γ I extra submission t different member
    exact failed ((representation_iff_all_fields B U a).mp certificate f)

theorem diagnostic_soundness :
    (∀ t, t ≠ .accepted → t ∈ tags B U a L Γ I extra submission →
      ∃ f, B.Failed U a f ∧ submission.evidence f = none) ∧
    (.accepted ∈ tags B U a L Γ I extra submission →
      B.AllFieldsPass U a ∧
      FailureClassification.utilityStatus B U a Γ I extra submission = .accepted) := by
  constructor
  · intro t different member
    obtain ⟨f, failed⟩ := nonaccepted_tag_failed B U a L Γ I extra submission t different member
    exact ⟨f, failed, FailureClassification.failure_forces_missing B U a submission f failed⟩
  · intro accepted
    have sound := accepted_tag_sound B U a L Γ I extra submission accepted
    exact ⟨(representation_iff_all_fields B U a).mp
      ((AuditResiduals.vector_empty_iff B U a L).mp sound.1), sound.2.2.2⟩

theorem nonaccepted_tag_blocks_usefulness (t : DiagnosticTag) (different : t ≠ .accepted)
    (member : t ∈ tags B U a L Γ I extra submission) :
    ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧
      (FailureClassification.utilityStatus B U a Γ I extra submission = .blocked ∨
        FailureClassification.utilityStatus B U a Γ I extra submission = .outsideScope) := by
  obtain ⟨f, failed⟩ := nonaccepted_tag_failed B U a L Γ I extra submission t different member
  have result := FailureClassification.failed_field_classification B U a Γ I extra submission f failed
  exact result.2

theorem overread_unavailable (c : B.Claim)
    (bad : L.audit.OverreadingDefect (L.claims c)) : B.claimed U a c ∧ ¬ B.available c := by
  refine ⟨(L.used c).mpr bad.1, ?_⟩
  intro available
  rcases ((L.available c).mp available).1 with visible | bridged
  · exact visible bad.2.1
  · exact bad.2.2 bridged

def contentStatus (c : B.Claim) : PaperClaimStatus := by
  classical
  exact if L.audit.OverreadingDefect (L.claims c) then .overread
    else if Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower c)
      PaperClaimStatus.accepted then .accepted
    else if I.vis (.lower c) = .outside then .outsideScope else .blocked

theorem content_overread_iff (c : B.Claim) : contentStatus B U a L Γ I c = .overread ↔
    L.audit.OverreadingDefect (L.claims c) := by
  classical
  by_cases bad : L.audit.OverreadingDefect (L.claims c)
  · simp [contentStatus, bad]
  · by_cases licensed : Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower c)
      PaperClaimStatus.accepted
    · simp [contentStatus, bad, licensed]
    · by_cases outside : I.vis (.lower c) = .outside <;> simp [contentStatus, bad, licensed, outside]

theorem overread_content_unlicensed (c : B.Claim)
    (bad : L.audit.OverreadingDefect (L.claims c)) :
    ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower c) PaperClaimStatus.accepted := by
  intro licensed
  exact (overread_unavailable B U a L c bad).2 licensed.1.2.2.1

theorem content_accepted_iff (c : B.Claim) : contentStatus B U a L Γ I c = .accepted ↔
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower c) PaperClaimStatus.accepted := by
  classical
  by_cases bad : L.audit.OverreadingDefect (L.claims c)
  · have rejected := overread_content_unlicensed B U a L Γ I c bad
    simp [contentStatus, bad, rejected]
  · by_cases licensed : Claims (DeclaredInstrumentJudgment.context B U a) Γ B I (.lower c)
      PaperClaimStatus.accepted
    · simp [contentStatus, bad, licensed]
    · by_cases outside : I.vis (.lower c) = .outside <;> simp [contentStatus, bad, licensed, outside]

end SixBirdsSAU.Framework.ResidualDiagnostics
