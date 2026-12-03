import SixBirdsSAU.Framework.AcceptedTrace
import SixBirdsSAU.Domain.TraceBoundaryCases

noncomputable section
namespace SixBirdsSAU.Domain.AcceptedTraceCases
open Framework Framework.TraceBoundary Framework.AcceptedTrace Framework.TraceCut
open Framework.NativePromotionBridge ExactSixUpgradeCases TraceBoundaryCases

def originalPolicy : Policy traceData where
  literal := Fin.cases (fun _ => .lower .quarterDescends) (fun _ _ => .lower .squareDescends)
  subject := Fin.cases
    (fun value claim => value = originalRaw.promoted ∧ claim = .lower .quarterDescends)
    (fun _ value claim => value = originalRaw.answer ∧ claim = .lower .squareDescends)
  lowerUses := [1]
  sourceAudit values records := nativePackage.bridge.AuditPasses (values 0) (values 1) ∧
    records = [.field .audit]
  provenanceAudit _ _ := nativePackage.native.packageAudits originalDeclaration.states
  replayAudit values steps := nativePackage.bridge.returns
    (nativePackage.bridge.expression (values 0)) (values 1) ∧ steps = [originalStep]
  thresholdAudit _ records := ∀ record ∈ records, originalIB.theta record

theorem original_audit_record_checks :
    originalIB.theta (.field .audit) ∧ originalIB.sourcePolicy (.field .audit) ∧
      originalIB.auditPolicy (.field .audit) := by
  have checked := (NativePromotionCases.imaginary_validated.2.1.1 .audit).2
  exact ⟨checked.2.1, checked.2.2.2.2.1, checked.2.2.2.1⟩

theorem original_literal_checks : LiteralChecks traceData originalPolicy 1 := by
  refine ⟨⟨rfl, rfl⟩, ImaginaryDefinitions.square_descends, rfl, rfl, ?_⟩
  rintro (blocked | registered)
  · exact blocked rfl
  · cases registered

theorem original_accepted : Accepted traceData traceScope originalPolicy := by
  obtain ⟨ordinary⟩ := submitted_validated_implies_certificate _ _ _ originalRaw.submission
    NativePromotionCases.imaginary_validated.1
  refine {
    typed := original_typed
    finalAnswer := ⟨originalRaw.answer, rfl, ?_⟩
    finalUsed := by simp [originalPolicy, traceData]
    bridgesAdmissible := ?_
    suppressedHandled := ?_
    sourceAudit := ⟨ordinary.audit, rfl⟩
    provenanceAudit := NativePromotionCases.imaginary_validated.2.2.1
    replayAudit := ⟨ordinary.auditedDescent.1, rfl⟩
    thresholdAudit := ?_
    recordsChecked := ?_
    lowerUsesChecked := ?_
    hiddenBlocked := ?_ }
  · exact (NativeLowerProfile.native_answer_iff lowerProfile lowerScope originalRaw.answer).mp
      (validated_lower_answer originalRaw originalDeclaration NativePromotionCases.imaginary_validated)
  · intro step member
    have same : step = originalStep := by simpa [traceData] using member
    subst step
    exact original_step_checks.2.2.2.2.1
  · intro node suppressed
    fin_cases node
    · exact Or.inl ⟨rfl, by simp [originalPolicy]⟩
    · change Visibility.visible = Visibility.suppressed at suppressed
      cases suppressed
  · intro record member
    have same : record = .field .audit := by simpa [traceData] using member
    subst record
    exact original_audit_record_checks.1
  · intro record member
    have same : record = .field .audit := by simpa [traceData] using member
    subst record
    exact original_audit_record_checks
  · intro node member
    have same : node = 1 := by simpa [originalPolicy] using member
    subst node
    exact original_literal_checks
  · intro node hidden _
    fin_cases node
    · exact Or.inl (by intro impossible; cases impossible)
    · exact False.elim (hidden.2 (Or.inl rfl))

theorem original_visibility_derived : LowerVisible traceData traceScope traceData.final :=
  final_visible traceData traceScope originalPolicy original_accepted

theorem original_accepted_boundary : ∃ node, Boundary traceData traceScope node :=
  accepted_boundary_existence traceData traceScope originalPolicy original_accepted original_hidden_ancestor

/-- The correct original answer can be read from the promoted input, while the
trace still names that hidden input itself as its final lower object. -/
def hiddenFinalData : Data 2 lowerProfile originalIB :=
  { traceData with
    final := 0
    lowerRead := (Fin.cases (fun _ => some (lowerProfile.query (.answer originalRaw.answer)))
      (fun _ answer => some (lowerProfile.query (.answer answer)))) }

def hiddenFinalScope : TraceBoundary.Scope hiddenFinalData lowerScope where
  ruleLegal := traceScope.ruleLegal
  discharge := traceScope.discharge
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := traceScope.sameBridges
  sameAnswerRecords := traceScope.sameAnswerRecords

def hiddenFinalPolicy : Policy hiddenFinalData where
  literal := originalPolicy.literal
  subject := originalPolicy.subject
  lowerUses := [0]
  sourceAudit := originalPolicy.sourceAudit
  provenanceAudit := originalPolicy.provenanceAudit
  replayAudit := originalPolicy.replayAudit
  thresholdAudit := originalPolicy.thresholdAudit

theorem hidden_final_has_same_accepted_answer :
    hiddenFinalData.lowerRead hiddenFinalData.final (hiddenFinalData.object hiddenFinalData.final) =
      traceData.lowerRead traceData.final (traceData.object traceData.final) ∧
    NativeLowerProfile.acceptedAnswer lowerProfile lowerScope originalRaw.answer ∧
    originalRaw.Validated originalDeclaration :=
  ⟨rfl, (NativeLowerProfile.native_answer_iff lowerProfile lowerScope originalRaw.answer).mp
    (validated_lower_answer originalRaw originalDeclaration NativePromotionCases.imaginary_validated),
    NativePromotionCases.imaginary_validated⟩

theorem hidden_final_is_hidden : Hidden hiddenFinalData hiddenFinalScope hiddenFinalData.final := by
  refine ⟨rfl, ?_⟩
  rintro (lower | ⟨step, member, target, _⟩)
  · norm_num [hiddenFinalData, traceData] at lower
  · have same : step = originalStep := by simpa [hiddenFinalData, traceData] using member
    subst step
    norm_num [originalStep, hiddenFinalData] at target

theorem hidden_final_keeps_local_checks_and_audits :
    Typed hiddenFinalData hiddenFinalScope ∧
    hiddenFinalPolicy.sourceAudit hiddenFinalData.object hiddenFinalData.auditRecords ∧
    hiddenFinalPolicy.provenanceAudit hiddenFinalData.object hiddenFinalData.auditRecords ∧
    hiddenFinalPolicy.replayAudit hiddenFinalData.object hiddenFinalData.steps ∧
    hiddenFinalPolicy.thresholdAudit hiddenFinalData.object hiddenFinalData.auditRecords := by
  refine ⟨⟨original_typed.1, ?_⟩, original_accepted.sourceAudit,
    original_accepted.provenanceAudit, original_accepted.replayAudit,
    original_accepted.thresholdAudit⟩
  rintro parent node ⟨rfl, rfl⟩ _ _
  exact ⟨originalStep, by simp [hiddenFinalData, traceData], rfl, rfl, original_step_checks⟩

theorem hidden_final_has_no_boundary : ∀ node, ¬ Boundary hiddenFinalData hiddenFinalScope node := by
  intro node boundary
  fin_cases node
  · exact hidden_final_is_hidden.2 boundary.1
  · have rank := boundary.2.1.le
    norm_num [hiddenFinalData] at rank

theorem hidden_final_literal_rejected : ¬ Accepted hiddenFinalData hiddenFinalScope hiddenFinalPolicy :=
  forbidden_literal_blocks hiddenFinalData hiddenFinalScope hiddenFinalPolicy 0
    (by simp [hiddenFinalPolicy]) (Or.inl (by intro impossible; cases impossible))

/-- Relabeling the whole quarter-turn as its descended square passes the square
policies but fails the original actual-object subject interpretation. -/
def launderedPolicy : Policy hiddenFinalData :=
  { hiddenFinalPolicy with literal := fun _ _ => .lower .squareDescends }

theorem laundered_flags_pass :
    originalIB.theta (launderedPolicy.literal 0 (hiddenFinalData.object 0)) ∧
    originalIB.sourcePolicy (launderedPolicy.literal 0 (hiddenFinalData.object 0)) ∧
    originalIB.auditPolicy (launderedPolicy.literal 0 (hiddenFinalData.object 0)) ∧
    ¬ originalIB.nonclaimRegister (launderedPolicy.literal 0 (hiddenFinalData.object 0)) :=
  ⟨ImaginaryDefinitions.square_descends, rfl, rfl, fun blocked => blocked rfl⟩

theorem laundered_subject_rejected : ¬ Accepted hiddenFinalData hiddenFinalScope launderedPolicy := by
  apply false_subject_blocks hiddenFinalData hiddenFinalScope launderedPolicy 0 (by simp [launderedPolicy, hiddenFinalPolicy])
  intro subject
  have wrong := subject.2
  change InstrumentLicensing.Claim.lower ImaginaryDefinitions.PhaseClaim.squareDescends =
    .lower .quarterDescends at wrong
  cases wrong

end SixBirdsSAU.Domain.AcceptedTraceCases
end
