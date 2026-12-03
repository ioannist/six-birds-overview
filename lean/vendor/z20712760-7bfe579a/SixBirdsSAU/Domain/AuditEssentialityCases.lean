import SixBirdsSAU.Domain.AcceptedTraceCases

/-!
A source-provenance requirement can make a promoted use indispensable even
when its whole actual payload has a lower representative. This is a control
for the replacement inference, not a realization of arbitrary source syntax.
The complete original phase lower profile and all its policies stay fixed;
the copy bridge and source-use instrument below are separately declared.
-/
noncomputable section
namespace SixBirdsSAU.Domain.AuditEssentialityCases
open Framework Framework.TraceBoundary Framework.AcceptedTrace Framework.TraceCut
open Framework.NativePromotionBridge TraceBoundaryCases ExactSixUpgradeCases

abbrev Answer := lowerProfile.data.Answer lowerProfile.problem
abbrev Payload := Answer × Bool

def lowerRepresentation : LowerTheoryMap Payload Answer := ⟨fun answer => (answer, true)⟩

def sourcePayload : Payload := (originalRaw.answer, true)

inductive Claim where
  | source (payload : Payload)
  | answer (value : Answer)
  | audit

def instrument : Instrument where
  Theory := Unit
  Claim := Claim
  Bridge := Unit
  vis := fun claim => match claim with
    | .source _ => .suppressed
    | _ => .visible
  theta := fun claim => match claim with
    | .source payload => ∃ answer, lowerRepresentation.map answer = payload
    | .answer value => NativeLowerProfile.acceptedAnswer lowerProfile lowerScope value
    | .audit => True
  bridgePolicy _ := True
  auditPolicy := fun claim => match claim with
    | .source _ => False
    | .answer value => value = originalRaw.answer
    | .audit => True
  sourcePolicy := fun claim => match claim with
    | .source _ => False
    | .answer value => value = originalRaw.answer
    | .audit => True
  nonclaimRegister := fun claim => match claim with
    | .source _ => True
    | _ => False

def copyStep : Step 2 instrument := ⟨0, 1, (), .answer originalRaw.answer⟩

def data : Data 2 lowerProfile instrument where
  edge a b := a = 0 ∧ b = 1
  earlier := by rintro a b ⟨rfl, rfl⟩; decide
  Object := Fin.cases Payload (fun _ => Answer)
  object := Fin.cases sourcePayload (fun _ => originalRaw.answer)
  Rule _ := Option Unit
  rule node := if node = 1 then some () else none
  bridgeCode _ code := code
  ownRead := Fin.cases Claim.source (fun _ => Claim.answer)
  lowerRead := Fin.cases (fun _ => none)
    (fun _ value => some (lowerProfile.query (.answer value)))
  promoted := Fin.cases true (fun _ => false)
  steps := [copyStep]
  auditRecords := [.audit]
  nonclaimRecords := []
  final := 1

def scope : TraceBoundary.Scope data lowerScope where
  ruleLegal _ _ _ := True
  discharge step source target := ∃ (left : step.source = 0) (right : step.target = 1),
    (cast (congrArg data.Object left) source).1 = cast (congrArg data.Object right) target
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := rfl
  sameAnswerRecords := traceScope.sameAnswerRecords

/-- The provenance check reads current layer labels, actual source payloads and
actual ancestry. A retained historical record alone cannot satisfy it. -/
def provenance {n : Nat} (raw : Data n lowerProfile instrument)
    (values : Values raw) : Prop :=
  let dag : Trace n := ⟨raw.edge, raw.earlier, fun _ => True, raw.final⟩
  ∃ node, raw.promoted node = true ∧ ∃ payload,
    raw.ownRead node (values node) = .source payload ∧ Reach dag node raw.final

def policy {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) : Policy raw where
  literal := raw.ownRead
  subject node value claim := claim = raw.ownRead node value
  lowerUses := [raw.final]
  sourceAudit _ records := records = [.audit]
  provenanceAudit values _ := provenance raw values
  replayAudit values steps := ∀ step ∈ steps,
    localScope.discharge step (values step.source) (values step.target)
  thresholdAudit _ records := ∀ record ∈ records, instrument.theta record

theorem original_answer_accepted :
    NativeLowerProfile.acceptedAnswer lowerProfile lowerScope originalRaw.answer :=
  AcceptedTraceCases.hidden_final_has_same_accepted_answer.2.1

theorem original_profile_saturated : NativeLowerProfile.saturated lowerProfile :=
  (validated_soundness originalRaw originalDeclaration NativePromotionCases.imaginary_validated).1

theorem payload_has_lower_representative :
    DescendsToLowerTheory lowerRepresentation sourcePayload originalRaw.answer := rfl

theorem comparison_is_strict : Strict (Prod.fst : Payload → Answer) id := by
  refine ⟨(originalRaw.answer, true), (originalRaw.answer, false), rfl, ?_⟩
  intro equal
  have different := congrArg Prod.snd equal
  cases different

theorem copy_checked : StepChecks data scope copyStep := by
  refine ⟨⟨rfl, rfl⟩, by simp [data, copyStep], rfl, ⟨rfl, rfl, rfl⟩,
    trivial, original_answer_accepted, rfl, rfl, (by intro impossible; exact impossible),
    lowerProfile.query (.answer originalRaw.answer), rfl, original_lower_checks⟩

theorem original_typed : Typed data scope := by
  refine ⟨fun _ => trivial, ?_⟩
  rintro parent node ⟨rfl, rfl⟩ _ _
  exact ⟨copyStep, by simp [data], rfl, rfl, copy_checked⟩

theorem original_hidden : Hidden data scope 0 := by
  refine ⟨rfl, ?_⟩
  rintro (lower | ⟨step, member, target, _⟩)
  · norm_num [data] at lower
  · have same : step = copyStep := by simpa [data] using member
    subst step
    norm_num [copyStep] at target

theorem source_is_final_ancestor : Reach (graph data scope) 0 data.final :=
  .step (b := 1) ⟨rfl, rfl⟩ (.refl _)

theorem original_accepted : Accepted data scope (policy data scope) := by
  refine {
    typed := original_typed
    finalAnswer := ⟨originalRaw.answer, rfl, original_answer_accepted⟩
    finalUsed := by simp [policy]
    bridgesAdmissible := fun _ _ => trivial
    suppressedHandled := ?_
    sourceAudit := rfl
    provenanceAudit := ⟨0, rfl, sourcePayload, rfl, .step (b := 1) ⟨rfl, rfl⟩ (.refl _)⟩
    replayAudit := ?_
    thresholdAudit := ?_
    recordsChecked := ?_
    lowerUsesChecked := ?_
    hiddenBlocked := ?_ }
  · intro node suppressed
    fin_cases node
    · exact Or.inl ⟨rfl, by simp [policy, data]⟩
    · change Visibility.visible = Visibility.suppressed at suppressed
      cases suppressed
  · intro step member
    have same : step = copyStep := by simpa [data] using member
    subst step
    exact copy_checked.2.2.2.1
  · intro record member
    have same : record = .audit := by simpa [data] using member
    subst record
    trivial
  · intro record member
    have same : record = .audit := by simpa [data] using member
    subst record
    exact ⟨trivial, trivial, trivial⟩
  · intro node member
    have same : node = 1 := by simpa [policy, data] using member
    subst node
    refine ⟨rfl, original_answer_accepted, rfl, rfl, ?_⟩
    rintro (impossible | member)
    · exact impossible
    · cases member
  · intro node hidden _
    fin_cases node
    · exact Or.inl trivial
    · exact False.elim (hidden.2 (Or.inl rfl))

/-- Both comparison presentations retain the same permitted copy operation and
accepted lower answer. Strictness is witnessed inside the accepted family. -/
def presentation (tag : Bool) : Data 2 lowerProfile instrument :=
  { data with object := Fin.cases (originalRaw.answer, tag) (fun _ => originalRaw.answer) }

def presentationScope (tag : Bool) : TraceBoundary.Scope (presentation tag) lowerScope where
  ruleLegal := scope.ruleLegal
  discharge := scope.discharge
  lowerVisibility := scope.lowerVisibility
  sameBridges := scope.sameBridges
  sameAnswerRecords := scope.sameAnswerRecords

theorem presentation_step_checked (tag : Bool) :
    StepChecks (presentation tag) (presentationScope tag) copyStep := copy_checked

theorem presentation_accepted (tag : Bool) :
    Accepted (presentation tag) (presentationScope tag)
      (policy (presentation tag) (presentationScope tag)) := by
  refine {
    typed := ?_
    finalAnswer := original_accepted.finalAnswer
    finalUsed := original_accepted.finalUsed
    bridgesAdmissible := original_accepted.bridgesAdmissible
    suppressedHandled := ?_
    sourceAudit := original_accepted.sourceAudit
    provenanceAudit := ⟨0, rfl, (originalRaw.answer, tag), rfl,
      .step (b := 1) ⟨rfl, rfl⟩ (.refl _)⟩
    replayAudit := ?_
    thresholdAudit := original_accepted.thresholdAudit
    recordsChecked := original_accepted.recordsChecked
    lowerUsesChecked := ?_
    hiddenBlocked := ?_ }
  · refine ⟨fun _ => trivial, ?_⟩
    rintro parent node ⟨rfl, rfl⟩ _ _
    exact ⟨copyStep, by simp [presentation, data], rfl, rfl, presentation_step_checked tag⟩
  · intro node suppressed
    fin_cases node
    · exact Or.inl ⟨rfl, by simp [policy, presentation, data]⟩
    · change Visibility.visible = Visibility.suppressed at suppressed
      cases suppressed
  · intro step member
    have same : step = copyStep := by simpa [presentation, data] using member
    subst step
    exact (presentation_step_checked tag).2.2.2.1
  · intro node member
    have same : node = 1 := by simpa [policy, presentation, data] using member
    subst node
    exact original_accepted.lowerUsesChecked 1 (by simp [policy, data])
  · intro node hidden _
    fin_cases node
    · exact Or.inl trivial
    · exact False.elim (hidden.2 (Or.inl rfl))

theorem accepted_presentations_are_strict :
    Strict (fun tag : Bool => (presentation tag).object 1)
      (fun tag : Bool => (presentation tag).object 0) := by
  refine ⟨true, false, rfl, ?_⟩
  intro equal
  have different := congrArg Prod.snd equal
  cases different

/-- Deleting the actual source-to-answer dependence leaves the accepted answer
unchanged. The active-source audit detects the lost ancestry. -/
def disconnectedData : Data 2 lowerProfile instrument :=
  { data with
    edge := fun _ _ => False
    earlier := by intro _ _ impossible; exact False.elim impossible
    steps := [] }

def disconnectedScope : TraceBoundary.Scope disconnectedData lowerScope where
  ruleLegal := scope.ruleLegal
  discharge := scope.discharge
  lowerVisibility := scope.lowerVisibility
  sameBridges := scope.sameBridges
  sameAnswerRecords := scope.sameAnswerRecords

theorem disconnected_same_answer_rejected :
    disconnectedData.object disconnectedData.final = data.object data.final ∧
    ¬ Accepted disconnectedData disconnectedScope (policy disconnectedData disconnectedScope) := by
  refine ⟨rfl, ?_⟩
  intro accepted
  obtain ⟨node, _, payload, record, path⟩ := accepted.provenanceAudit
  have equal : node = disconnectedData.final := by
    cases path with
    | refl => rfl
    | step edge _ => exact False.elim edge
  subst node
  change Claim.answer originalRaw.answer = Claim.source payload at record
  cases record

/-- Every finite lower-only replacement loses the required active promoted
source use, regardless of its values, rules, size, answer or audit archive. -/
theorem lower_only_provenance_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (values : Values raw) (lowerOnly : ∀ node, raw.promoted node = false) :
    ¬ provenance raw values := by
  rintro ⟨node, promoted, _⟩
  rw [lowerOnly node] at promoted
  cases promoted

theorem lower_only_acceptance_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope)
    (lowerOnly : ∀ node, raw.promoted node = false) :
    ¬ Accepted raw localScope (policy raw localScope) := fun accepted =>
  lower_only_provenance_rejected raw raw.object lowerOnly accepted.provenanceAudit

/-- A source claim cannot become a checked bridge target under this same
instrument, even when a new rule or lower readout is proposed for it. -/
theorem source_claim_step_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (step : Step n instrument)
    (payload : Payload) (record : step.record = .source payload) :
    ¬ StepChecks raw localScope step := by
  intro checked
  rcases checked with ⟨_, _, _, _, _, _, _, _, allowed, _⟩
  rw [record] at allowed
  exact allowed trivial

theorem promoted_source_hidden {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (node : Fin n) (payload : Payload)
    (promoted : raw.promoted node = true)
    (source : raw.ownRead node (raw.object node) = .source payload) :
    Hidden raw localScope node := by
  apply TraceBoundary.promoted_forbidden_hidden raw localScope node promoted
  rw [source]
  trivial

/-- The actual source-use audit requires a hidden final ancestor, not merely
a true promotion label. This holds for every finite trace and scope with the
same original lower profile and declared source-use instrument. -/
theorem provenance_hidden_final_ancestor {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope)
    (checked : provenance raw raw.object) :
    ∃ node, Hidden raw localScope node ∧ Reach (graph raw localScope) node raw.final := by
  obtain ⟨node, promoted, payload, source, path⟩ := checked
  have carry : ∀ {a b : Fin n},
      Reach (⟨raw.edge, raw.earlier, fun _ => True, raw.final⟩ : Trace n) a b →
        Reach (graph raw localScope) a b := by
    intro a b travel
    induction travel with
    | refl => exact .refl _
    | step edge _ ih => exact .step edge ih
  exact ⟨node, promoted_source_hidden raw localScope node payload promoted source, carry path⟩

/-- This replacement class allows promoted-but-bridged visible nodes and
arbitrary irrelevant hidden nodes. Only the final dependency cone is visible. -/
theorem visible_final_cone_provenance_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope)
    (visible : ∀ node, Reach (graph raw localScope) node raw.final → LowerVisible raw localScope node) :
    ¬ provenance raw raw.object := by
  intro checked
  obtain ⟨node, hidden, path⟩ := provenance_hidden_final_ancestor raw localScope checked
  exact hidden.2 (visible node path)

theorem visible_final_cone_acceptance_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope)
    (visible : ∀ node, Reach (graph raw localScope) node raw.final → LowerVisible raw localScope node) :
    ¬ Accepted raw localScope (policy raw localScope) := fun accepted =>
  visible_final_cone_provenance_rejected raw localScope visible accepted.provenanceAudit

theorem all_visible_acceptance_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope)
    (visible : ∀ node, LowerVisible raw localScope node) :
    ¬ Accepted raw localScope (policy raw localScope) :=
  visible_final_cone_acceptance_rejected raw localScope (fun node _ => visible node)

/-- The selected payload has a lower representative, but no uniform reader
recovers both actual accepted source presentations from their lower answers. -/
theorem accepted_source_not_recoverable_from_answer :
    ¬ ∃ read : Answer → Payload, ∀ tag : Bool,
      read ((presentation tag).object 1) = (presentation tag).object 0 := by
  rintro ⟨read, reconstruct⟩
  have positive := reconstruct true
  have negative := reconstruct false
  have same : (originalRaw.answer, true) = (originalRaw.answer, false) :=
    positive.symm.trans negative
  have different := congrArg Prod.snd same
  cases different

/-- This actual replacement uses the existing lower representative. The object,
answer, edges, rule codes, bridge records and whole original I0 remain fixed. -/
def loweredData : Data 2 lowerProfile instrument :=
  { data with
    promoted := fun _ => false
    ownRead := Fin.cases (fun value => .answer value.1) (fun _ => Claim.answer) }

def loweredScope : TraceBoundary.Scope loweredData lowerScope where
  ruleLegal := scope.ruleLegal
  discharge := scope.discharge
  lowerVisibility := scope.lowerVisibility
  sameBridges := scope.sameBridges
  sameAnswerRecords := scope.sameAnswerRecords

theorem lowered_step_checked : StepChecks loweredData loweredScope copyStep := copy_checked

theorem lowered_typed : Typed loweredData loweredScope := by
  refine ⟨fun _ => trivial, ?_⟩
  intro parent _ _ hidden _
  exact False.elim (Bool.noConfusion hidden.1)

/-- All other acceptance clauses hold for the concrete lower replacement; the
only unavailable field in this constructor is the original provenance check. -/
theorem lowered_acceptance_iff_provenance :
    Accepted loweredData loweredScope (policy loweredData loweredScope) ↔
      provenance loweredData loweredData.object := by
  constructor
  · exact fun accepted => accepted.provenanceAudit
  · intro sourceUse
    refine {
      typed := lowered_typed
      finalAnswer := ⟨originalRaw.answer, rfl, original_answer_accepted⟩
      finalUsed := by simp [policy]
      bridgesAdmissible := fun _ _ => trivial
      suppressedHandled := ?_
      sourceAudit := rfl
      provenanceAudit := sourceUse
      replayAudit := ?_
      thresholdAudit := ?_
      recordsChecked := ?_
      lowerUsesChecked := ?_
      hiddenBlocked := ?_ }
    · intro node suppressed
      fin_cases node <;> change Visibility.visible = Visibility.suppressed at suppressed <;> cases suppressed
    · intro step member
      have same : step = copyStep := by simpa [loweredData, data] using member
      subst step
      exact lowered_step_checked.2.2.2.1
    · intro record member
      have same : record = .audit := by simpa [loweredData, data] using member
      subst record
      trivial
    · intro record member
      have same : record = .audit := by simpa [loweredData, data] using member
      subst record
      exact ⟨trivial, trivial, trivial⟩
    · intro node member
      have same : node = 1 := by simpa [policy, loweredData, data] using member
      subst node
      refine ⟨rfl, original_answer_accepted, rfl, rfl, ?_⟩
      rintro (impossible | member)
      · exact impossible
      · cases member
    · intro _ hidden _
      exact False.elim (Bool.noConfusion hidden.1)

theorem lowered_same_answer_rejected :
    loweredData.object loweredData.final = data.object data.final ∧
    NativeLowerProfile.acceptedAnswer lowerProfile lowerScope originalRaw.answer ∧
    ¬ Accepted loweredData loweredScope (policy loweredData loweredScope) :=
  ⟨rfl, original_answer_accepted,
    lower_only_acceptance_rejected loweredData loweredScope (fun _ => rfl)⟩

/-- The actual support is hidden, strict comparison and saturation hold, and
all finite lower-only replacements fail the provenance audit. Its whole payload
nevertheless belongs to the image of the declared lower representation. -/
theorem audit_essential_use_with_descending_payload :
    Accepted data scope (policy data scope) ∧
    NativeLowerProfile.saturated lowerProfile ∧
    Strict (Prod.fst : Payload → Answer) id ∧
    Hidden data scope 0 ∧ Reach (graph data scope) 0 data.final ∧
    DescendsToLowerTheory lowerRepresentation sourcePayload originalRaw.answer ∧
    (∀ {n : Nat} (raw : Data n lowerProfile instrument)
      (localScope : TraceBoundary.Scope raw lowerScope),
      (∀ node, raw.promoted node = false) → ¬ Accepted raw localScope (policy raw localScope)) :=
  ⟨original_accepted, original_profile_saturated, comparison_is_strict,
    original_hidden, source_is_final_ancestor, payload_has_lower_representative,
    fun raw localScope => lower_only_acceptance_rejected raw localScope⟩

/-- The stronger replacement control uses actual lower visibility throughout
the final cone. It does not identify every source EssProm substitution grammar
or turn pointwise representation into whole-family mathematical descent. -/
theorem audit_essential_use_with_visible_replacement_obstruction :
    Accepted data scope (policy data scope) ∧
    NativeLowerProfile.saturated lowerProfile ∧
    Strict (Prod.fst : Payload → Answer) id ∧
    Hidden data scope 0 ∧ Reach (graph data scope) 0 data.final ∧
    DescendsToLowerTheory lowerRepresentation sourcePayload originalRaw.answer ∧
    (∀ {n : Nat} (raw : Data n lowerProfile instrument)
      (localScope : TraceBoundary.Scope raw lowerScope),
      (∀ node, Reach (graph raw localScope) node raw.final → LowerVisible raw localScope node) →
        ¬ Accepted raw localScope (policy raw localScope)) :=
  ⟨original_accepted, original_profile_saturated, comparison_is_strict,
    original_hidden, source_is_final_ancestor, payload_has_lower_representative,
    fun raw localScope => visible_final_cone_acceptance_rejected raw localScope⟩

end SixBirdsSAU.Domain.AuditEssentialityCases
end
