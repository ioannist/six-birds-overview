import SixBirdsSAU.Framework.RepresentationCertificate

/-!
Logical acceptance and failure boundaries for declared representation profiles.
Every check refers to the same profile, structure, expression and answer. These
are logical conditions, not an algorithm deciding arbitrary mathematical tests.
-/

namespace SixBirdsSAU.Framework

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

inductive CertificateField where
  | saturation
  | strictness
  | nonDescent
  | descent
  | resolution
  | audit
  deriving DecidableEq, Repr

def RepresentationContext.FieldPasses (field : CertificateField) : Prop :=
  match field with
  | .saturation => ProfileSaturated P p
  | .strictness => Strict B.oldView B.newView
  | .nonDescent => ¬ B.lowerRepresentable U
  | .descent => B.AuditedReturn U a
  | .resolution => ProfileAcceptedAnswer P p a
  | .audit => B.AuditPasses U a

def RepresentationContext.Failed (field : CertificateField) : Prop :=
  ¬ B.FieldPasses U a field

def RepresentationContext.AllFieldsPass : Prop :=
  ∀ field, B.FieldPasses U a field

theorem RepresentationProofPackage.allFieldsPass (W : RepresentationProofPackage B U a) :
    B.AllFieldsPass U a := by
  intro field
  cases field
  · exact W.saturation
  · exact W.strictness
  · exact W.nonDescent
  · exact W.auditedDescent
  · exact W.resolution
  · exact W.audit

theorem representation_iff_all_fields : RepresentationSAU B U a ↔ B.AllFieldsPass U a := by
  constructor
  · rintro ⟨W⟩
    exact W.allFieldsPass
  · intro checks
    exact ⟨{
      saturation := checks .saturation
      strictness := checks .strictness
      nonDescent := checks .nonDescent
      auditedDescent := checks .descent
      resolution := checks .resolution
      audit := checks .audit }⟩

theorem representation_acceptance_boundary : RepresentationSAU B U a ↔
    ∀ field, ¬ B.Failed U a field := by
  classical
  rw [representation_iff_all_fields]
  constructor
  · intro checks field failed
    exact failed (checks field)
  · intro noFailures field
    exact Classical.byContradiction (noFailures field)

theorem representation_failure_blocks (field : CertificateField) (failed : B.Failed U a field) :
    ¬ RepresentationSAU B U a := by
  intro certificate
  exact failed ((representation_iff_all_fields B U a).mp certificate field)

theorem representation_any_failure_blocks (failed : ∃ field, B.Failed U a field) :
    ¬ RepresentationSAU B U a := by
  obtain ⟨field, failure⟩ := failed
  exact representation_failure_blocks B U a field failure

theorem representation_no_saturation (failure : ¬ ProfileSaturated P p) :
    (∃ candidate : Cand0 P p, CandidatePasses P p candidate) ∧ ¬ RepresentationSAU B U a := by
  classical
  refine ⟨?_, representation_failure_blocks B U a .saturation failure⟩
  apply Classical.byContradiction
  intro noCandidate
  apply failure
  intro candidate passes
  exact noCandidate ⟨candidate, passes⟩

theorem representation_no_strictness (failure : ¬ Strict B.oldView B.newView) :
    ¬ RepresentationSAU B U a := by
  exact representation_failure_blocks B U a .strictness failure

theorem representation_not_hidden (representable : B.lowerRepresentable U) :
    ¬ RepresentationSAU B U a := by
  apply representation_failure_blocks B U a .nonDescent
  intro nonDescent
  exact nonDescent representable

theorem representation_no_audited_return (failure : ¬ B.AuditedReturn U a) :
    ¬ RepresentationSAU B U a := by
  rintro ⟨W⟩
  exact failure W.auditedDescent

theorem representation_irrelevant_return
    (_returns : B.returns (B.expression U) a) (failure : ¬ ProfileAcceptedAnswer P p a) :
    ¬ RepresentationSAU B U a := by
  rintro ⟨W⟩
  exact failure W.resolution

theorem representation_bad_audit (failure : ¬ B.AuditPasses U a) :
    ¬ RepresentationSAU B U a := by
  exact representation_failure_blocks B U a .audit failure

theorem representation_bad_gate (failure : B.gate U a ≠ PaperGateStatus.pass) :
    ¬ RepresentationSAU B U a := by
  apply representation_bad_audit B U a
  intro audit
  exact failure audit.2.1

theorem representation_overread (c : B.Claim)
    (claimed : B.claimed U a c) (unavailable : ¬ B.available c) :
    ¬ RepresentationSAU B U a := by
  apply representation_bad_audit B U a
  intro audit
  exact unavailable (audit.2.2.1 c claimed)

theorem representation_smuggled (source : B.Source)
    (used : B.usedSources U a source) (undeclared : ¬ B.declaredSources source) :
    ¬ RepresentationSAU B U a := by
  apply representation_bad_audit B U a
  intro audit
  exact undeclared (audit.2.2.2.1 source used)

theorem representation_nonclaim_violation (c : B.Claim)
    (claimed : B.claimed U a c) (excluded : ¬ B.permitted c) :
    ¬ RepresentationSAU B U a := by
  apply representation_bad_audit B U a
  intro audit
  exact excluded (audit.2.2.2.2 c claimed)

/-- Failed checks are truth-valued; absent submitted evidence is a separate notion. -/
inductive DiagnosticTag where
  | accepted
  | convenient
  | nonStrict
  | notHidden
  | unreturned
  | irrelevant
  | failedAudit
  | smuggled
  | overread
  deriving DecidableEq, Repr

def RepresentationContext.Diagnosis (claimStatus : PaperClaimStatus) (tag : DiagnosticTag) : Prop :=
  match tag with
  | .accepted => claimStatus = PaperClaimStatus.accepted ∧ RepresentationSAU B U a
  | .convenient => B.Failed U a .saturation
  | .nonStrict => B.Failed U a .strictness
  | .notHidden => B.Failed U a .nonDescent
  | .unreturned => B.Failed U a .descent
  | .irrelevant => B.Failed U a .resolution
  | .failedAudit => B.Failed U a .audit
  | .smuggled => ∃ source, B.usedSources U a source ∧ ¬ B.declaredSources source
  | .overread => ∃ c, B.claimed U a c ∧ ¬ B.available c

theorem diagnostic_soundness (claimStatus : PaperClaimStatus) (tag : DiagnosticTag)
    (diagnosed : B.Diagnosis U a claimStatus tag) :
    (tag = .accepted → B.AllFieldsPass U a ∧ claimStatus = PaperClaimStatus.accepted) ∧
    (tag ≠ .accepted → ∃ field, B.Failed U a field) := by
  constructor
  · intro accepted
    subst tag
    exact ⟨(representation_iff_all_fields B U a).mp diagnosed.2, diagnosed.1⟩
  · intro notAccepted
    cases tag with
    | accepted => exact False.elim (notAccepted rfl)
    | convenient => exact ⟨.saturation, diagnosed⟩
    | nonStrict => exact ⟨.strictness, diagnosed⟩
    | notHidden => exact ⟨.nonDescent, diagnosed⟩
    | unreturned => exact ⟨.descent, diagnosed⟩
    | irrelevant => exact ⟨.resolution, diagnosed⟩
    | failedAudit => exact ⟨.audit, diagnosed⟩
    | smuggled =>
      obtain ⟨source, used, undeclared⟩ := diagnosed
      refine ⟨.audit, ?_⟩
      intro audit
      exact undeclared (audit.2.2.2.1 source used)
    | overread =>
      obtain ⟨c, claimed, unavailable⟩ := diagnosed
      refine ⟨.audit, ?_⟩
      intro audit
      exact unavailable (audit.2.2.1 c claimed)

/-- Logical validation of a typed package needs no independent soundness slot. -/
def RepresentationUseful : Prop := ∃ U a, RepresentationSAU B U a

theorem representation_certificate_soundness (W : RepresentationProofPackage B U a) :
    ProfileSaturated P p ∧ ProfileAcceptedAnswer P p a ∧
    Strict B.oldView B.newView ∧ ¬ B.lowerRepresentable U ∧ B.AuditedReturn U a ∧
    B.AuditPasses U a ∧ RepresentationUseful B := by
  exact ⟨W.saturation, W.resolution, W.strictness, W.nonDescent, W.auditedDescent,
    W.audit, U, a, ⟨W⟩⟩

theorem representation_no_collapse (W : RepresentationProofPackage B U a) :
    ¬ B.lowerRepresentable U := by
  intro literalization
  exact W.nonDescent literalization

theorem representation_no_notation (W : RepresentationProofPackage B U a) :
    ¬ ∃ recover : B.Old → B.New, ∀ s, B.newView s = recover (B.oldView s) := by
  obtain ⟨s, t, same, different⟩ := W.strictness
  rintro ⟨recover, commutes⟩
  exact different ((commutes s).trans (congrArg recover same) |>.trans (commutes t).symm)

/-- The source instantiation rules require actual fixed-instance non-descent. -/
theorem representation_from_witnesses
    (saturated : ProfileSaturated P p) (strict : Strict B.oldView B.newView)
    (nonDescent : ¬ B.lowerRepresentable U) (descent : B.AuditedReturn U a)
    (resolution : ProfileAcceptedAnswer P p a) (audit : B.AuditPasses U a) :
    RepresentationSAU B U a := by
  refine ⟨?_⟩
  exact ⟨saturated, strict, nonDescent, descent, resolution, audit⟩

/-- A submitted nonclaim violation is an actual audit failure. -/
theorem representation_audit_disjunction_blocks
    (failure : (∃ c, B.claimed U a c ∧ ¬ B.available c) ∨
      (∃ source, B.usedSources U a source ∧ ¬ B.declaredSources source) ∨
      ¬ B.admissible U ∨ B.gate U a ≠ PaperGateStatus.pass ∨
      (∃ c, B.claimed U a c ∧ ¬ B.permitted c)) :
    ¬ RepresentationSAU B U a := by
  rcases failure with overread | smuggled | inadmissible | badGate | nonclaim
  · obtain ⟨c, claimed, unavailable⟩ := overread
    exact representation_overread B U a c claimed unavailable
  · obtain ⟨source, used, undeclared⟩ := smuggled
    exact representation_smuggled B U a source used undeclared
  · apply representation_bad_audit B U a
    intro audit
    exact inadmissible audit.1
  · exact representation_bad_gate B U a badGate
  · obtain ⟨c, claimed, excluded⟩ := nonclaim
    exact representation_nonclaim_violation B U a c claimed excluded

/-- The audited-return definition already includes resolution and audit checks. -/
theorem audited_return_excludes_failed_resolution (returned : B.AuditedReturn U a)
    (failed : ¬ ProfileAcceptedAnswer P p a) : False := by
  exact failed returned.2.1

theorem audited_return_excludes_failed_audit (returned : B.AuditedReturn U a)
    (failed : ¬ B.AuditPasses U a) : False := by
  exact failed returned.2.2

end SixBirdsSAU.Framework
