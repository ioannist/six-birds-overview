import SixBirdsSAU.Domain.AuditEssentialityCases
import SixBirdsSAU.Framework.RootProfile

/-!
An actual descending identity operation can be required by a provenance audit.
The lower answer is an explicit input to the copy program, not an output newly
solving the original problem. The original complete native lower profile stays
fixed; this source-use/copy instrument is separately declared. Package-interface
strictness, mathematical update descent and operational source use are checked
separately. Full source StrictUsefulTrace recognition remains open.
-/
noncomputable section
namespace SixBirdsSAU.Domain.AuditEssentialityUpdateCases
open Framework Framework.TraceBoundary Framework.AcceptedTrace Framework.TraceCut
open ImaginaryDefinitions TraceBoundaryCases ExactSixUpgradeCases

abbrev Answer := lowerProfile.data.Answer lowerProfile.problem

def sourceOperation : Phase → Phase := id

def copyProgram (input : Answer) (_operation : Phase → Phase) : Answer := input

theorem copy_program_input (input : Answer) (operation : Phase → Phase) :
    copyProgram input operation = input := rfl

theorem source_descends : ExactUpdateDescends shadow sourceOperation :=
  ⟨id, fun _ => rfl⟩

theorem source_iterates_descend (n : Nat) :
    ExactUpdateDescends shadow (sourceOperation^[n]) :=
  ⟨id^[n], RootProfile.iterate_descends shadow sourceOperation id (fun _ => rfl) n⟩

theorem declared_interfaces_strict : Strict shadow (id : Phase → Phase) := literal_strictness

inductive Claim where
  | operation (value : Phase → Phase)
  | answer (value : Answer)
  | audit

def instrument : Instrument where
  Theory := Unit
  Claim := Claim
  Bridge := Unit
  vis := fun claim => match claim with
    | .operation _ => .suppressed
    | _ => .visible
  theta := fun claim => match claim with
    | .operation value => ExactUpdateDescends shadow value
    | .answer value => NativeLowerProfile.acceptedAnswer lowerProfile lowerScope value
    | .audit => True
  bridgePolicy _ := True
  sourcePolicy := fun claim => match claim with
    | .operation _ => False
    | .answer value => value = originalRaw.answer
    | .audit => True
  auditPolicy := fun claim => match claim with
    | .operation _ => False
    | .answer value => value = originalRaw.answer
    | .audit => True
  nonclaimRegister := fun claim => match claim with
    | .operation _ => True
    | _ => False

def copyStep : Step 3 instrument := ⟨1, 2, (), .answer originalRaw.answer⟩

def inputStep : Step 3 instrument := ⟨0, 2, (), .answer originalRaw.answer⟩

def data : Data 3 lowerProfile instrument where
  edge a b := (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)
  earlier := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  Object := Fin.cases Answer (Fin.cases (Phase → Phase) (fun _ => Answer))
  object := Fin.cases originalRaw.answer (Fin.cases sourceOperation
    (fun _ => copyProgram originalRaw.answer sourceOperation))
  Rule _ := Option Unit
  rule node := if node = 2 then some () else none
  bridgeCode _ code := code
  ownRead := Fin.cases Claim.answer (Fin.cases Claim.operation (fun _ => Claim.answer))
  lowerRead := Fin.cases (fun input => some (lowerProfile.query (.answer input)))
    (Fin.cases (fun _ => none) (fun _ value => some (lowerProfile.query (.answer value))))
  promoted := Fin.cases false (Fin.cases true (fun _ => false))
  steps := [inputStep, copyStep]
  auditRecords := [.audit]
  nonclaimRecords := []
  final := 2

/-- The exact-update expression is supplied by the explicit accepted lower
input's own operation. The required identity source adds no mathematical
information to it. This is a separately declared copy context, not the
original square-constructor context with its quarter-turn subject gate. -/
def copyContext (input : Answer) : UpdateContext literalProfile () := by
  classical
  exact {
    State := Phase
    Lower := RealShadow
    PromotedView := Phase
    Claim := PhaseClaim
    Source := Answer
    shadow := shadow
    promotedView := id
    expression := fun _ => input.operation ∘ input.operation
    lowerReturn := fun answer => answer.lower
    available := imaginaryInstrument.theta
    permitted := imaginaryInstrument.auditPolicy
    claimed := fun _ _ claim => claim = .squareDescends
    declaredSources := fun source => source = input ∧
      NativeLowerProfile.acceptedAnswer lowerProfile lowerScope source
    usedSources := fun _ _ source => source = input
    admissible := fun operation => operation = sourceOperation
    gate := fun operation answer => if operation = sourceOperation ∧ answer = input
      then .pass else .fail }


def scope : TraceBoundary.Scope data lowerScope where
  ruleLegal node _ value := ∀ target : node = 2,
    cast (congrArg data.Object target) value = data.object 0
  discharge step source target := ∃ right : step.target = 2,
    (∃ left : step.source = 0,
      cast (congrArg data.Object left) source = cast (congrArg data.Object right) target) ∨
    (∃ left : step.source = 1,
      cast (congrArg data.Object left) source = sourceOperation ∧
      (copyContext (data.object 0)).AuditedReturn (cast (congrArg data.Object left) source)
        (cast (congrArg data.Object right) target))
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := rfl
  sameAnswerRecords := traceScope.sameAnswerRecords

def provenance {n : Nat} (raw : Data n lowerProfile instrument) (values : Values raw) : Prop :=
  let dag : Trace n := ⟨raw.edge, raw.earlier, fun _ => True, raw.final⟩
  ∃ node, raw.promoted node = true ∧
    raw.ownRead node (values node) = .operation sourceOperation ∧ Reach dag node raw.final

def policy {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n)) : Policy raw where
  literal := raw.ownRead
  subject node value claim := claim = raw.ownRead node value
  lowerUses := uses
  sourceAudit _ records := records = [.audit]
  provenanceAudit values _ := provenance raw values
  replayAudit values steps := ∀ step ∈ steps,
    localScope.discharge step (values step.source) (values step.target)
  thresholdAudit _ records := ∀ record ∈ records, instrument.theta record

def actualPolicy := policy data scope [0, 2]

theorem input_accepted : NativeLowerProfile.acceptedAnswer lowerProfile lowerScope (data.object 0) :=
  AuditEssentialityCases.original_answer_accepted

theorem native_and_numeric_answer_agree (answer : Answer) :
  NativeLowerProfile.acceptedAnswer lowerProfile lowerScope answer ↔
      ProfileAcceptedAnswer literalProfile () answer :=
  NativeLowerProfile.numeric_answer_iff literalProfile () NativeTheoryCases.lowerPackage (Equiv.refl _) answer

theorem final_is_copy_of_input : data.object data.final = data.object 0 := rfl

theorem source_is_actual_identity : data.object 1 = sourceOperation := rfl

theorem actual_source_descends : ExactUpdateDescends shadow (data.object 1) := source_descends

theorem actual_interfaces_strict :
    Strict (copyContext (data.object 0)).shadow (copyContext (data.object 0)).promotedView :=
  declared_interfaces_strict

theorem copy_context_audit :
    (copyContext (data.object 0)).AuditPasses (data.object 1) (data.object data.final) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change (if data.object 1 = sourceOperation ∧ data.object data.final = data.object 0
      then PaperGateStatus.pass else .fail) = .pass
    rw [if_pos ⟨rfl, rfl⟩]
  · intro claim used
    change claim = .squareDescends at used
    subst claim
    exact square_descends
  · intro source used
    change source = data.object 0 at used
    refine ⟨used, ?_⟩
    rw [used]
    exact input_accepted
  · intro claim used
    exact used

theorem copy_context_audited_return :
    (copyContext (data.object 0)).AuditedReturn (data.object 1) (data.object data.final) :=
  ⟨square_descends, (native_and_numeric_answer_agree _).mp input_accepted, copy_context_audit⟩

theorem input_checked : StepChecks data scope inputStep := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, by simp [data, inputStep], rfl,
    ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, trivial, input_accepted, rfl, rfl,
    (by intro impossible; exact impossible),
    lowerProfile.query (.answer originalRaw.answer), rfl, original_lower_checks⟩


theorem copy_checked : StepChecks data scope copyStep := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, by simp [data, copyStep], rfl,
    ⟨rfl, Or.inr ⟨rfl, rfl, copy_context_audited_return⟩⟩, trivial, input_accepted, rfl, rfl,
    (by intro impossible; exact impossible),
    lowerProfile.query (.answer originalRaw.answer), rfl, original_lower_checks⟩

theorem input_discharge_iff (values : Values data) :
    scope.discharge inputStep (values 0) (values 2) ↔ values 0 = values 2 := by
  constructor
  · rintro ⟨right, (⟨left, copied⟩ | ⟨left, _⟩)⟩
    · exact copied
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) left)
  · intro copied
    exact ⟨rfl, Or.inl ⟨rfl, copied⟩⟩

theorem source_discharge_iff (values : Values data) :
    scope.discharge copyStep (values 1) (values 2) ↔
      values 1 = sourceOperation ∧ (copyContext (data.object 0)).AuditedReturn (values 1) (values 2) := by
  constructor
  · rintro ⟨right, (⟨left, _⟩ | ⟨left, subject, returned⟩)⟩
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) left)
    · exact ⟨subject, returned⟩
  · intro checked
    exact ⟨rfl, Or.inr ⟨rfl, checked⟩⟩

/-- Replay binds the current input value and the actual source/return pair.
Neither an archived input nor equality of closed selected values suffices. -/
theorem replay_iff (values : Values data) :
    actualPolicy.replayAudit values data.steps ↔
      values 0 = values 2 ∧ values 1 = sourceOperation ∧
        (copyContext (data.object 0)).AuditedReturn (values 1) (values 2) := by
  constructor
  · intro replay
    have input := replay inputStep (by simp [data])
    have source := replay copyStep (by simp [data])
    exact ⟨(input_discharge_iff values).mp input, (source_discharge_iff values).mp source⟩
  · rintro ⟨copied, source, returned⟩ step member
    have same : step = inputStep ∨ step = copyStep := by simpa [data] using member
    rcases same with rfl | rfl
    · exact (input_discharge_iff values).mpr copied
    · exact (source_discharge_iff values).mpr ⟨source, returned⟩

def changedInputValues (input : Answer) : Values data :=
  Fin.cases input (Fin.cases sourceOperation (fun _ => data.object 2))

/-- Changing the current lower input while retaining the old source/output
passes replay exactly when the new input still equals that output. -/
theorem changed_input_replay_iff (input : Answer) :
    actualPolicy.replayAudit (changedInputValues input) data.steps ↔ input = data.object 2 := by
  rw [replay_iff]
  constructor
  · exact fun checked => checked.1
  · intro copied
    exact ⟨copied, rfl, copy_context_audited_return⟩

theorem source_hidden : Hidden data scope 1 := by
  apply TraceBoundary.promoted_forbidden_hidden data scope 1 rfl
  trivial

theorem source_final_ancestor : Reach (graph data scope) 1 data.final :=
  .step (b := 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)

theorem hidden_unique (node : Fin 3) (hidden : Hidden data scope node) : node = 1 := by
  fin_cases node
  · exact False.elim (hidden.2 (Or.inl rfl))
  · rfl
  · exact False.elim (hidden.2 (Or.inl rfl))

/-- Every actual hidden node has the source operation type and an exact
mathematical shadow. No selected copy-context gate is needed for this fact. -/
theorem every_hidden_operation_descends (node : Fin 3) (hidden : Hidden data scope node) :
    ∃ same : node = 1,
      ExactUpdateDescends shadow (cast (congrArg data.Object same) (data.object node)) := by
  have same := hidden_unique node hidden
  subst node
  exact ⟨rfl, actual_source_descends⟩

theorem actual_typed : Typed data scope := by
  constructor
  · intro node target
    fin_cases node
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) target)
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) target)
    · rfl
  · rintro parent node (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hidden _
    · exact False.elim (hidden.2 (Or.inl rfl))
    · exact ⟨copyStep, by simp [data], rfl, rfl, copy_checked⟩

theorem actual_accepted : Accepted data scope actualPolicy := by
  refine {
    typed := actual_typed
    finalAnswer := ⟨originalRaw.answer, rfl, input_accepted⟩
    finalUsed := by simp [actualPolicy, policy, data]
    bridgesAdmissible := fun _ _ => trivial
    suppressedHandled := ?_
    sourceAudit := rfl
    provenanceAudit := ⟨1, rfl, rfl, .step (b := 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)⟩
    replayAudit := ?_
    thresholdAudit := ?_
    recordsChecked := ?_
    lowerUsesChecked := ?_
    hiddenBlocked := ?_ }
  · intro node suppressed
    fin_cases node
    · change Visibility.visible = Visibility.suppressed at suppressed
      cases suppressed
    · exact Or.inl ⟨rfl, by simp [actualPolicy, policy, data]⟩
    · change Visibility.visible = Visibility.suppressed at suppressed
      cases suppressed
  · intro step member
    have same : step = inputStep ∨ step = copyStep := by simpa [data] using member
    rcases same with rfl | rfl
    · exact input_checked.2.2.2.1
    · exact copy_checked.2.2.2.1
  · intro record member
    have same : record = .audit := by simpa [data] using member
    subst record
    trivial
  · intro record member
    have same : record = .audit := by simpa [data] using member
    subst record
    exact ⟨trivial, trivial, trivial⟩
  · intro node member
    have used : node = 0 ∨ node = 2 := by simpa [actualPolicy, policy] using member
    rcases used with rfl | rfl <;>
      refine ⟨rfl, input_accepted, rfl, rfl, ?_⟩ <;>
      rintro (impossible | member)
    · exact impossible
    · cases member
    · exact impossible
    · cases member
  · intro node hidden _
    fin_cases node
    · exact False.elim (hidden.2 (Or.inl rfl))
    · exact Or.inl trivial
    · exact False.elim (hidden.2 (Or.inl rfl))

theorem provenance_requires_hidden_source {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (checked : provenance raw raw.object) :
    ∃ node, Hidden raw localScope node ∧ Reach (graph raw localScope) node raw.final := by
  obtain ⟨node, promoted, source, path⟩ := checked
  have hidden : Hidden raw localScope node := by
    apply TraceBoundary.promoted_forbidden_hidden raw localScope node promoted
    rw [source]
    trivial
  have carry : ∀ {a b : Fin n},
      Reach (⟨raw.edge, raw.earlier, fun _ => True, raw.final⟩ : Trace n) a b →
        Reach (graph raw localScope) a b := by
    intro a b travel
    induction travel with
    | refl => exact .refl _
    | step edge _ ih => exact .step edge ih
  exact ⟨node, hidden, carry path⟩

theorem visible_final_cone_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n))
    (visible : ∀ node, Reach (graph raw localScope) node raw.final → LowerVisible raw localScope node) :
    ¬ Accepted raw localScope (policy raw localScope uses) := by
  intro accepted
  obtain ⟨node, hidden, path⟩ :=
    provenance_requires_hidden_source raw localScope accepted.provenanceAudit
  exact hidden.2 (visible node path)

/-- All recorded data are actual values. The operation's exact mathematical
descent coexists with unavoidable hidden use under this declared audit. -/
theorem descending_update_with_audit_required_hidden_use :
    Accepted data scope actualPolicy ∧
    NativeLowerProfile.saturated lowerProfile ∧
    Strict (copyContext (data.object 0)).shadow (copyContext (data.object 0)).promotedView ∧
    ExactUpdateDescends shadow (data.object 1) ∧
    Hidden data scope 1 ∧ Reach (graph data scope) 1 data.final ∧
    data.object data.final = data.object 0 ∧
    (∀ {n : Nat} (raw : Data n lowerProfile instrument)
      (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n)),
      (∀ node, Reach (graph raw localScope) node raw.final → LowerVisible raw localScope node) →
        ¬ Accepted raw localScope (policy raw localScope uses)) :=
  ⟨actual_accepted, AuditEssentialityCases.original_profile_saturated,
    actual_interfaces_strict, actual_source_descends, source_hidden,
    source_final_ancestor, final_is_copy_of_input,
    fun raw localScope uses => visible_final_cone_rejected raw localScope uses⟩


theorem copy_context_expression_from_input (input : Answer) (operation : Phase → Phase) :
    (copyContext input).expression operation = input.operation ∘ input.operation := rfl


theorem copy_context_non_descent_false :
    ¬ (copyContext (data.object 0)).NonDesc (data.object 1) :=
  fun failed => failed source_descends

theorem copy_context_no_sau :
    ¬ SAU (copyContext (data.object 0)) (data.object 1) (data.object data.final) := by
  rintro ⟨certificate⟩
  exact copy_context_non_descent_false certificate.nonDescent

theorem source_claim_true_but_forbidden :
    instrument.theta (.operation (data.object 1)) ∧
    ¬ instrument.sourcePolicy (.operation (data.object 1)) ∧
    ¬ instrument.auditPolicy (.operation (data.object 1)) ∧
    instrument.nonclaimRegister (.operation (data.object 1)) :=
  ⟨actual_source_descends, fun impossible => impossible,
    fun impossible => impossible, trivial⟩

theorem identity_candidate_rejected :
    ¬ NativeLowerProfile.candidatePasses lowerProfile (id : RealShadow → RealShadow) :=
  AuditEssentialityCases.original_profile_saturated id

/-- The audited expression comes from the existing lower input, not any
iterate of the required identity operation. The native square-reflection law
cannot be applied by silently changing this actual constructor. -/
theorem copy_expression_not_source_iterate (n : Nat) :
    (copyContext (data.object 0)).expression (data.object 1) ≠ (data.object 1)^[n] := by
  change quarterTurn ∘ quarterTurn ≠ (id : Phase → Phase)^[n]
  rw [Function.iterate_id]
  intro same
  have equation := congrArg (fun operation : Phase → Phase =>
    (operation (phaseEquiv Cases.Imaginary.C4.one)).val) same
  norm_num [Function.comp_apply, quarterTurn, phaseEquiv, phaseState, ComplexPhase.phase] at equation

/-- Actual accepted hidden use, a saturated original candidate class, strict
package interfaces and an audited copy return do not alone force the source
operation's mathematical non-descent. Full source EssProm and comparison-state
recognition are separate applicability obligations. -/
theorem accepted_audited_copy_with_descending_source :
    Accepted data scope actualPolicy ∧
    NativeLowerProfile.saturated lowerProfile ∧
    Strict (copyContext (data.object 0)).shadow (copyContext (data.object 0)).promotedView ∧
    (copyContext (data.object 0)).AuditedReturn (data.object 1) (data.object data.final) ∧
    ¬ (copyContext (data.object 0)).NonDesc (data.object 1) ∧
    ¬ SAU (copyContext (data.object 0)) (data.object 1) (data.object data.final) :=
  ⟨actual_accepted, AuditEssentialityCases.original_profile_saturated,
    actual_interfaces_strict, copy_context_audited_return,
    copy_context_non_descent_false, copy_context_no_sau⟩

end SixBirdsSAU.Domain.AuditEssentialityUpdateCases
end
