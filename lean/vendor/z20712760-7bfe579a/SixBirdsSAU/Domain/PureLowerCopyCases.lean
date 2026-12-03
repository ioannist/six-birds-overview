import SixBirdsSAU.Domain.AuditEssentialityUpdateCases

/-!
Pure lower negative certificates and a descending source in a copy trace.
The new profile retains the original half-step problem and its candidate test,
and accepts a checked negative answer, as allowed by the source definition.
It is separate from the original promoted positive/composite certificate.
Replacement is defined on active uses of the actual source claim. Its source
EssProm and hidden-support interpretation must be reviewed separately.
-/
noncomputable section
namespace SixBirdsSAU.Domain.PureLowerCopyCases
universe u v
open Framework Framework.TraceBoundary Framework.AcceptedTrace Framework.TraceCut
open ImaginaryDefinitions

abbrev LowerOperation := RealShadow → RealShadow

/-- A negative answer to the actual half-step problem. Its problem datum and
proof quantify only over the original lower carrier; no promoted operation
occurs in a field. The answer is an explicitly declared input to copying. -/
structure Answer where
  datum : LowerOperation
  noHalfStep : ∀ candidate : LowerOperation, candidate ∘ candidate ≠ reversal

def inputAnswer : Answer := ⟨reversal, fun candidate same => no_half_step ⟨candidate, same⟩⟩

def problemDefect : LowerOperation ⊕ Answer → Nat := by
  classical
  exact fun query => match query with
    | .inl candidate => halfStepDefect candidate
    | .inr answer => if answer.datum = reversal then 0 else 1

abbrev State := RealShadow × Bool

def projection : State → RealShadow := Prod.fst
def sectionMap (y : RealShadow) : State := (y, false)
def sourceOperation : State → State := id
def sourcePermitted (operation : State → State) : Prop := operation = sourceOperation

def answerDefect (answer : Answer) : Nat := by
  classical
  exact problemDefect (.inr answer)

def profile : LowerProblemProfile where
  LowerTheory := RealShadow
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => LowerOperation
  Answer := fun _ => Answer
  Defect := fun _ => Nat
  lowerDefect := fun _ candidate => problemDefect (.inl candidate)
  answerDefect := fun _ => answerDefect
  lowerEvaluation := fun _ defect => defect = 0
  visibleOrBridged := fun _ _ => True
  sourcePolicy := fun _ _ => True
  auditPolicy := fun _ _ => True
  lowerNonclaims := fun _ _ => True

theorem candidate_test_unchanged (candidate : LowerOperation) :
    CandidatePasses profile () candidate ↔ CandidatePasses literalProfile () candidate := Iff.rfl

theorem candidate_pass_iff (candidate : LowerOperation) :
    CandidatePasses profile () candidate ↔ candidate ∘ candidate = reversal :=
  halfStep_pass_iff candidate

theorem profile_saturated : ProfileSaturated profile () := literalProfile_saturated

theorem one_defect_for_both_roles :
    (∀ candidate, profile.lowerDefect () candidate = problemDefect (.inl candidate)) ∧
    (∀ answer, profile.answerDefect () answer = problemDefect (.inr answer)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem answer_accepted_iff (answer : Answer) :
    ProfileAcceptedAnswer profile () answer ↔ answer.datum = reversal := by
  classical
  simp [ProfileAcceptedAnswer, AcceptedAnswer, AnswerPasses, EvalTheta0, profile, answerDefect, problemDefect]

/-- The answer actually settles the original half-step question negatively.
Its certificate is not just a bare reversal readout. -/
theorem negative_answer_solves_problem (answer : Answer)
    (accepted : ProfileAcceptedAnswer profile () answer) :
    ¬ ∃ candidate : LowerOperation, candidate ∘ candidate = answer.datum := by
  rintro ⟨candidate, square⟩
  rw [(answer_accepted_iff answer).mp accepted] at square
  exact answer.noHalfStep candidate square

def wrongDatumAnswer : Answer := ⟨id, inputAnswer.noHalfStep⟩

theorem wrong_datum_rejected : ¬ ProfileAcceptedAnswer profile () wrongDatumAnswer := by
  intro accepted
  have same := (answer_accepted_iff wrongDatumAnswer).mp accepted
  have scalar := congrArg (fun operation : LowerOperation =>
    (operation (realEquiv Cases.Imaginary.Y3.pos)).val) same
  norm_num [wrongDatumAnswer, reversal, realEquiv, realState, realValue] at scalar

/-- The problem datum agrees with the original accepted reversal readouts.
The new certificate answers the same-layer question negatively; it is not the
original positive/composite certificate with its operation discarded. -/
theorem same_reversal_readout_iff (answer : Answer) :
    ProfileAcceptedAnswer profile () answer ↔
      ∃ original : RootCompositeAnswer,
        ProfileAcceptedAnswer literalProfile () original ∧ original.lower = answer.datum := by
  rw [answer_accepted_iff]
  constructor
  · intro same
    exact ⟨rootAnswer, rootAnswer_accepted, same.symm⟩
  · rintro ⟨original, accepted, readout⟩
    exact readout.symm.trans accepted.1

def lowerProfile : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile profile () NativeTheoryCases.lowerPackage (Equiv.refl _)

def lowerScope : NativeLowerProfile.Scope lowerProfile := NativeLowerProfile.emptyScope _

theorem native_answer_iff (answer : Answer) :
    NativeLowerProfile.acceptedAnswer lowerProfile lowerScope answer ↔ answer.datum = reversal :=
  (NativeLowerProfile.numeric_answer_iff profile () NativeTheoryCases.lowerPackage
    (Equiv.refl _) answer).trans (answer_accepted_iff answer)

theorem native_saturated : NativeLowerProfile.saturated lowerProfile := profile_saturated

/-- Candidate closure would convert a negative answer into a positive
half-step. It fails for this substantive problem, despite one shared defect
function and a lower accepted negative certificate. -/
theorem lower_negative_answer_does_not_reflect_to_candidate :
    ¬ ∃ recover : Answer → LowerOperation, ∀ answer,
      ProfileAcceptedAnswer profile () answer → CandidatePasses profile () (recover answer) := by
  rintro ⟨recover, law⟩
  exact profile_saturated (recover inputAnswer) (law inputAnswer ((answer_accepted_iff _).mpr rfl))

theorem source_descends : ExactUpdateDescends projection sourceOperation := ⟨id, fun _ => rfl⟩

theorem source_iterates_descend (n : Nat) :
    ExactUpdateDescends projection (sourceOperation^[n]) :=
  ⟨id^[n], RootProfile.iterate_descends projection sourceOperation id (fun _ => rfl) n⟩

def liftedInput (input : LowerOperation) (state : State) : State :=
  (input (projection state), state.2)

def lowerOperationEmbedding : LowerTheoryMap (State → State) LowerOperation := ⟨liftedInput⟩

theorem lift_identity : liftedInput (id : LowerOperation) = sourceOperation := rfl

theorem lift_composition (first second : LowerOperation) :
    liftedInput (first ∘ second) = liftedInput first ∘ liftedInput second := rfl

theorem lift_injective : Function.Injective liftedInput := by
  intro first second same
  funext y
  exact congrArg Prod.fst (congrFun same (sectionMap y))

theorem source_has_lower_theory_representative :
    DescendsToLowerTheory lowerOperationEmbedding sourceOperation (id : LowerOperation) := rfl

theorem source_lower_theory_non_descent_false :
    ¬ DoesNotDescendToLowerTheory lowerOperationEmbedding sourceOperation :=
  fun absent => absent id source_has_lower_theory_representative

def copyExpression (input : Answer) (operation : State → State) : State → State :=
  operation ∘ liftedInput input.datum

def copyProgram (input : Answer) (operation : State → State) : Answer :=
  ⟨fun y => projection (operation (sectionMap (input.datum y))), input.noHalfStep⟩

theorem copy_program_identity (input : Answer) : copyProgram input sourceOperation = input := rfl

theorem lifted_input_descends (input : LowerOperation) :
    ExactUpdateDescends projection (liftedInput input) := ⟨input, fun _ => rfl⟩

theorem copy_expression_descends (input : Answer) (operation : State → State)
    (descends : ExactUpdateDescends projection operation) :
    ExactUpdateDescends projection (copyExpression input operation) := by
  obtain ⟨lower, law⟩ := descends
  exact ⟨lower ∘ input.datum, fun state => law (liftedInput input.datum state)⟩

theorem actual_copy_descends (input : Answer) :
    ∀ state, projection (copyExpression input sourceOperation state) = input.datum (projection state) :=
  fun _ => rfl

theorem actual_copy_has_lower_theory_representative (input : Answer) :
    DescendsToLowerTheory lowerOperationEmbedding (copyExpression input sourceOperation) input.datum := rfl

theorem actual_interfaces_strict : Strict projection (id : State → State) := by
  refine ⟨(realEquiv Cases.Imaginary.Y3.pos, false),
    (realEquiv Cases.Imaginary.Y3.pos, true), rfl, ?_⟩
  intro same
  have impossible := congrArg Prod.snd same
  cases impossible

def copyContext (input : Answer) : UpdateContext profile () := by
  classical
  exact {
    State := State
    Lower := RealShadow
    PromotedView := State
    Claim := Unit
    Source := Answer ⊕ (State → State)
    shadow := projection
    promotedView := id
    expression := copyExpression input
    lowerReturn := Answer.datum
    available := fun _ => True
    permitted := fun _ => True
    claimed := fun _ _ _ => True
    declaredSources := fun used => match used with
      | .inl lower => lower = input ∧ ProfileAcceptedAnswer profile () lower
      | .inr operation => sourcePermitted operation
    usedSources := fun operation _ used => match used with
      | .inl lower => lower = input
      | .inr source => source = operation
    admissible := sourcePermitted
    gate := fun operation answer => if operation = sourceOperation ∧ answer = copyProgram input operation
      then .pass else .fail }

theorem copy_context_audit (input : Answer) (accepted : ProfileAcceptedAnswer profile () input) :
    (copyContext input).AuditPasses sourceOperation input := by
  classical
  refine ⟨rfl, ?_, fun _ _ => trivial, ?_, fun _ _ => trivial⟩
  · change (if sourceOperation = sourceOperation ∧ input = copyProgram input sourceOperation
      then PaperGateStatus.pass else .fail) = .pass
    rw [if_pos ⟨rfl, rfl⟩]
  · intro used same
    cases used with
    | inl lower => exact ⟨same, same.symm ▸ accepted⟩
    | inr operation => exact same

theorem copy_context_return (input : Answer) (accepted : ProfileAcceptedAnswer profile () input) :
    (copyContext input).AuditedReturn sourceOperation input :=
  ⟨actual_copy_descends input, accepted, copy_context_audit input accepted⟩

inductive Claim where
  | operation (value : State → State)
  | answer (value : Answer)
  | audit

/-- The instrument includes the actual comparison interfaces in its theory
value. Its only suppressed subject is a state operation. -/
structure Interfaces where
  lower : State → RealShadow
  upper : State → State
  operationLift : LowerOperation → State → State

def interfaces : Interfaces := ⟨projection, id, liftedInput⟩

def instrument : Instrument where
  Theory := Interfaces
  Claim := Claim
  Bridge := Interfaces
  vis := fun claim => match claim with
    | .operation _ => .suppressed
    | _ => .visible
  theta := fun claim => match claim with
    | .operation value => ExactUpdateDescends interfaces.lower value
    | .answer value => NativeLowerProfile.acceptedAnswer lowerProfile lowerScope value
    | .audit => True
  bridgePolicy bridge := bridge = interfaces
  sourcePolicy := fun claim => match claim with
    | .operation operation => sourcePermitted operation
    | _ => True
  auditPolicy := fun claim => match claim with
    | .operation operation => sourcePermitted operation
    | _ => True
  nonclaimRegister := fun claim => match claim with
    | .operation _ => True
    | _ => False

def inputStep : Step 3 instrument := ⟨0, 2, interfaces, .answer inputAnswer⟩
def sourceStep : Step 3 instrument := ⟨1, 2, interfaces, .answer inputAnswer⟩

def data : Data 3 lowerProfile instrument where
  edge a b := (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)
  earlier := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  Object := Fin.cases Answer (Fin.cases (State → State) (fun _ => Answer))
  object := Fin.cases inputAnswer (Fin.cases sourceOperation
    (fun _ => copyProgram inputAnswer sourceOperation))
  Rule _ := Option Interfaces
  rule node := if node = 2 then some interfaces else none
  bridgeCode _ code := code
  ownRead := Fin.cases Claim.answer (Fin.cases Claim.operation (fun _ => Claim.answer))
  lowerRead := Fin.cases (fun input => some (lowerProfile.query (.answer input)))
    (Fin.cases (fun _ => none) (fun _ value => some (lowerProfile.query (.answer value))))
  promoted := Fin.cases false (Fin.cases true (fun _ => false))
  steps := [inputStep, sourceStep]
  auditRecords := [.audit]
  nonclaimRecords := []
  final := 2

def lowerVisibility : VisibilityAudit lowerProfile.instrument := ⟨[], [], fun _ _ => False⟩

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
  lowerVisibility := lowerVisibility
  sameBridges := rfl
  sameAnswerRecords := fun _ _ => Iff.rfl

def provenance {n : Nat} (raw : Data n lowerProfile instrument) (values : Values raw) : Prop :=
  let dag : Trace n := ⟨raw.edge, raw.earlier, fun _ => True, raw.final⟩
  ∃ node, raw.promoted node = true ∧
    raw.ownRead node (values node) = .operation sourceOperation ∧ Reach dag node raw.final

def policy {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n)) : Policy raw where
  literal := raw.ownRead
  subject node value claim := claim = raw.ownRead node value
  lowerUses := uses
  sourceAudit values records := records = [.audit] ∧ ∀ node operation,
    raw.ownRead node (values node) = .operation operation →
      instrument.sourcePolicy (.operation operation)
  provenanceAudit values _ := provenance raw values
  replayAudit values steps := ∀ step ∈ steps, localScope.discharge step (values step.source) (values step.target)
  thresholdAudit _ records := ∀ record ∈ records, instrument.theta record

def actualPolicy := policy data scope [0, 2]

/-- Every actual operation claim is checked, rather than checking only the
already licensed subject. This law reads the current source value. -/
theorem source_audit_iff (values : Values data) :
    actualPolicy.sourceAudit values data.auditRecords ↔ values 1 = sourceOperation := by
  constructor
  · intro checked
    exact checked.2 1 (values 1) rfl
  · intro licensed
    refine ⟨rfl, ?_⟩
    intro node operation same
    fin_cases node
    · change Claim.answer _ = .operation operation at same
      cases same
    · change Claim.operation (values 1) = .operation operation at same
      change operation = sourceOperation
      exact (Claim.operation.inj same).symm.trans licensed
    · change Claim.answer _ = .operation operation at same
      cases same

theorem input_accepted : NativeLowerProfile.acceptedAnswer lowerProfile lowerScope (data.object 0) :=
  (native_answer_iff _).mpr rfl

theorem lower_checks : LowerChecks data scope (lowerProfile.query (.answer inputAnswer)) := by
  have checks := input_accepted.2.1
  exact checks

theorem actual_copy_return :
    (copyContext (data.object 0)).AuditedReturn (data.object 1) (data.object data.final) :=
  copy_context_return inputAnswer ((answer_accepted_iff _).mpr rfl)

theorem input_checked : StepChecks data scope inputStep := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, by simp [data, inputStep], rfl,
    ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, input_accepted, trivial, trivial,
    (by intro impossible; exact impossible), lowerProfile.query (.answer inputAnswer), rfl, lower_checks⟩

theorem source_checked : StepChecks data scope sourceStep := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, by simp [data, sourceStep], rfl,
    ⟨rfl, Or.inr ⟨rfl, rfl, actual_copy_return⟩⟩, rfl, input_accepted, trivial, trivial,
    (by intro impossible; exact impossible), lowerProfile.query (.answer inputAnswer), rfl, lower_checks⟩

theorem input_discharge_iff (values : Values data) :
    scope.discharge inputStep (values 0) (values 2) ↔ values 0 = values 2 := by
  constructor
  · rintro ⟨_, (⟨_, copied⟩ | ⟨left, _⟩)⟩
    · exact copied
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) left)
  · intro copied
    exact ⟨rfl, Or.inl ⟨rfl, copied⟩⟩

theorem source_discharge_iff (values : Values data) :
    scope.discharge sourceStep (values 1) (values 2) ↔
      values 1 = sourceOperation ∧ (copyContext (data.object 0)).AuditedReturn (values 1) (values 2) := by
  constructor
  · rintro ⟨_, (⟨left, _⟩ | ⟨_, subject, returned⟩)⟩
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) left)
    · exact ⟨subject, returned⟩
  · intro checked
    exact ⟨rfl, Or.inr ⟨rfl, checked⟩⟩

theorem replay_iff (values : Values data) :
    actualPolicy.replayAudit values data.steps ↔
      values 0 = values 2 ∧ values 1 = sourceOperation ∧
        (copyContext (data.object 0)).AuditedReturn (values 1) (values 2) := by
  constructor
  · intro replay
    exact ⟨(input_discharge_iff values).mp (replay inputStep (by simp [data])),
      (source_discharge_iff values).mp (replay sourceStep (by simp [data]))⟩
  · rintro ⟨copied, source, returned⟩ step member
    have same : step = inputStep ∨ step = sourceStep := by simpa [data] using member
    rcases same with rfl | rfl
    · exact (input_discharge_iff values).mpr copied
    · exact (source_discharge_iff values).mpr ⟨source, returned⟩

def changedInputValues (input : Answer) : Values data :=
  Fin.cases input (Fin.cases sourceOperation (fun _ => data.object 2))

theorem changed_input_replay_iff (input : Answer) :
    actualPolicy.replayAudit (changedInputValues input) data.steps ↔ input = data.object 2 := by
  rw [replay_iff]
  constructor
  · exact fun checked => checked.1
  · intro copied
    exact ⟨copied, rfl, actual_copy_return⟩

/-- The source is actually evaluated by the program. Another descending
operation changes the output, rather than merely changing an audit label. -/
theorem different_descending_source_changes_output :
    ExactUpdateDescends projection (liftedInput (fun _ => realEquiv Cases.Imaginary.Y3.zero)) ∧
      (copyProgram inputAnswer (liftedInput (fun _ => realEquiv Cases.Imaginary.Y3.zero))).datum ≠ reversal := by
  refine ⟨lifted_input_descends _, ?_⟩
  intro same
  have scalar := congrArg (fun answer : LowerOperation => (answer (realEquiv Cases.Imaginary.Y3.pos)).val) same
  norm_num [copyProgram, liftedInput, projection, sectionMap, reversal,
    realEquiv, realState, realValue, inputAnswer] at scalar

theorem declared_interfaces_are_source_interfaces :
    interfaces.lower = (copyContext (data.object 0)).shadow ∧
    interfaces.upper = (copyContext (data.object 0)).promotedView ∧
    interfaces.upper = data.object 1 := ⟨rfl, rfl, rfl⟩

theorem actual_bridge_lower_operator_embedding :
    sourceStep.bridge.operationLift = lowerOperationEmbedding.map := rfl

def StrictTrace : Prop :=
  Strict sourceStep.bridge.lower sourceStep.bridge.upper ∧
    sourceStep ∈ data.steps ∧ StepChecks data scope sourceStep

theorem actual_trace_strict : StrictTrace :=
  ⟨actual_interfaces_strict, by simp [data], source_checked⟩

theorem source_hidden : Hidden data scope 1 := by
  apply TraceBoundary.promoted_forbidden_hidden data scope 1 rfl
  trivial

theorem source_ancestor : Reach (graph data scope) 1 data.final :=
  .step (b := 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)

theorem hidden_unique (node : Fin 3) (hidden : Hidden data scope node) : node = 1 := by
  fin_cases node
  · exact False.elim (hidden.2 (Or.inl rfl))
  · rfl
  · exact False.elim (hidden.2 (Or.inl rfl))

theorem every_hidden_operation_descends (node : Fin 3) (hidden : Hidden data scope node) :
    ∃ same : node = 1,
      ExactUpdateDescends projection (cast (congrArg data.Object same) (data.object node)) := by
  have same := hidden_unique node hidden
  subst node
  exact ⟨rfl, source_descends⟩

theorem every_hidden_operation_has_lower_theory_representative (node : Fin 3)
    (hidden : Hidden data scope node) :
    ∃ same : node = 1, ∃ lower : LowerOperation,
      DescendsToLowerTheory lowerOperationEmbedding
        (cast (congrArg data.Object same) (data.object node)) lower := by
  have same := hidden_unique node hidden
  subst node
  exact ⟨rfl, id, source_has_lower_theory_representative⟩

theorem actual_typed : Typed data scope := by
  constructor
  · intro node target
    fin_cases node
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) target)
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) target)
    · rfl
  · rintro parent node (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hidden _
    · exact False.elim (hidden.2 (Or.inl rfl))
    · exact ⟨sourceStep, by simp [data], rfl, rfl, source_checked⟩

theorem actual_accepted : Accepted data scope actualPolicy := by
  refine {
    typed := actual_typed
    finalAnswer := ⟨inputAnswer, rfl, input_accepted⟩
    finalUsed := by simp [actualPolicy, policy, data]
    bridgesAdmissible := by
      intro step member
      have same : step = inputStep ∨ step = sourceStep := by simpa [data] using member
      rcases same with rfl | rfl <;> rfl
    suppressedHandled := ?_
    sourceAudit := (source_audit_iff data.object).mpr rfl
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
    have same : step = inputStep ∨ step = sourceStep := by simpa [data] using member
    rcases same with rfl | rfl
    · exact input_checked.2.2.2.1
    · exact source_checked.2.2.2.1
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
      refine ⟨rfl, input_accepted, trivial, trivial, ?_⟩ <;>
      rintro (impossible | member)
    · exact impossible
    · cases member
    · exact impossible
    · cases member
  · intro node hidden _
    have same := hidden_unique node hidden
    subst node
    exact Or.inl trivial

theorem provenance_requires_hidden_source {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (checked : provenance raw raw.object) :
    ∃ node, Hidden raw localScope node ∧
      raw.ownRead node (raw.object node) = .operation sourceOperation ∧
      Reach (graph raw localScope) node raw.final := by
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
  exact ⟨node, hidden, source, carry path⟩

/-- This replacement relation preserves the fixed native profile and the
whole declared copy instrument by its types. It permits arbitrary new finite
graphs, unrelated hidden nodes and rule scopes. The active uses of the replaced
source claim must be lower-visible, its exact lower representative is supplied,
and the whole typed lower certificate, audit record and replay are preserved. Rule scopes
are deliberately unrestricted: the negative theorem covers any restriction
that identifies the same original rule meanings. -/
structure LowerReplacement {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) where
  representative : LowerOperation
  represents : ∀ state, projection (sourceOperation state) = representative (projection state)
  answerType : raw.Object raw.final ≃ Answer
  actualAnswer : answerType (raw.object raw.final) = inputAnswer
  answerReadout : ∀ value, raw.lowerRead raw.final value =
    some (lowerProfile.query (.answer (answerType value)))
  finalReadout : raw.lowerRead raw.final (raw.object raw.final) =
    some (lowerProfile.query (.answer inputAnswer))
  sameAuditRecord : raw.auditRecords = [.audit]
  replay : ∀ step ∈ raw.steps, localScope.discharge step (raw.object step.source) (raw.object step.target)
  sourceUsesVisible : ∀ node, Reach (graph raw localScope) node raw.final →
    raw.ownRead node (raw.object node) = .operation sourceOperation → LowerVisible raw localScope node

theorem lower_replacement_rejected {n : Nat} (raw : Data n lowerProfile instrument)
    (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n))
    (replacement : LowerReplacement raw localScope) :
    ¬ Accepted raw localScope (policy raw localScope uses) := by
  intro accepted
  obtain ⟨node, hidden, source, path⟩ :=
    provenance_requires_hidden_source raw localScope accepted.provenanceAudit
  exact hidden.2 (replacement.sourceUsesVisible node path source)

def EssPromAt (node : Fin 3) : Prop :=
  Hidden data scope node ∧ Reach (graph data scope) node data.final ∧
    ∀ {n : Nat} (raw : Data.{u,v} n lowerProfile instrument)
      (localScope : TraceBoundary.Scope raw lowerScope) (uses : List (Fin n)),
      LowerReplacement raw localScope → ¬ Accepted raw localScope (policy raw localScope uses)

theorem actual_essential : EssPromAt.{u,v} 1 :=
  ⟨source_hidden, source_ancestor, fun raw localScope uses =>
    lower_replacement_rejected raw localScope uses⟩

/-- The four pre-certificate clauses in the declared exact-update trace
interpretation. The full source correspondence is recorded in the review. -/
def DeclaredStrictUsefulTrace : Prop :=
  Accepted data scope actualPolicy ∧ NativeLowerProfile.saturated lowerProfile ∧
    StrictTrace ∧ EssPromAt.{u,v} 1

theorem actual_strict_useful_trace : DeclaredStrictUsefulTrace.{u,v} :=
  ⟨actual_accepted, native_saturated, actual_trace_strict, actual_essential⟩

theorem actual_no_sau : ¬ SAU (copyContext inputAnswer) sourceOperation inputAnswer := by
  rintro ⟨certificate⟩
  exact certificate.nonDescent source_descends

/-- Identity cannot provide the mathematical non-descent field for any exact
update context, irrespective of its expression, answer or audit policies. -/
theorem identity_has_no_exact_update_sau {P : LowerProblemProfile} {p : P.Problem}
    (context : UpdateContext P p) (answer : Ans0 P p) :
    ¬ SAU context (id : context.State → context.State) answer := by
  rintro ⟨certificate⟩
  exact certificate.nonDescent ⟨id, fun _ => rfl⟩

theorem declared_source_licensed_but_lower_claim_forbidden :
    instrument.theta (.operation sourceOperation) ∧
    instrument.sourcePolicy (.operation sourceOperation) ∧
    instrument.auditPolicy (.operation sourceOperation) ∧
    instrument.nonclaimRegister (.operation sourceOperation) :=
  ⟨source_descends, rfl, rfl, trivial⟩

theorem no_hidden_non_descending_operation :
    ¬ ∃ node, Hidden data scope node ∧ ∃ same : node = 1,
      ¬ ExactUpdateDescends projection (cast (congrArg data.Object same) (data.object node)) := by
  rintro ⟨node, _, same, absent⟩
  subst node
  exact absent source_descends

theorem descending_rule_words (operations : List (State → State))
    (laws : ∀ operation ∈ operations, ExactUpdateDescends projection operation) :
    ExactUpdateDescends projection (operations.foldr Function.comp id) := by
  induction operations with
  | nil => exact source_descends
  | cons head tail ih =>
    obtain ⟨lowerHead, headLaw⟩ := laws head (by simp)
    obtain ⟨lowerTail, tailLaw⟩ := ih (fun operation member => laws operation (by simp [member]))
    refine ⟨lowerHead ∘ lowerTail, ?_⟩
    intro state
    exact (headLaw _).trans (congrArg lowerHead (tailLaw state))

def lowerProgram (input : Answer) : Answer := ⟨id ∘ input.datum, input.noHalfStep⟩

theorem rule_lower_translation (input : Answer) :
    copyProgram input sourceOperation = lowerProgram input := rfl

def lowerStep : Step 2 instrument := ⟨0, 1, interfaces, .answer inputAnswer⟩

/-- Delete the promoted identity node and execute its exact lower translation.
Every object is a lower negative certificate; no promoted endomap is stored in a field. -/
def lowerData : Data 2 lowerProfile instrument where
  edge a b := a = 0 ∧ b = 1
  earlier := by rintro a b ⟨rfl, rfl⟩; decide
  Object _ := Answer
  object _ := lowerProgram inputAnswer
  Rule _ := Option Interfaces
  rule node := if node = 1 then some interfaces else none
  bridgeCode _ code := code
  ownRead _ := Claim.answer
  lowerRead _ value := some (lowerProfile.query (.answer value))
  promoted _ := false
  steps := [lowerStep]
  auditRecords := [.audit]
  nonclaimRecords := []
  final := 1

def lowerTraceScope : TraceBoundary.Scope lowerData lowerScope where
  ruleLegal _ _ _ := True
  discharge _ source target := target = lowerProgram source
  lowerVisibility := lowerVisibility
  sameBridges := rfl
  sameAnswerRecords := fun _ _ => Iff.rfl

def lowerPolicy := policy lowerData lowerTraceScope [0, 1]

theorem lower_step_checked : StepChecks lowerData lowerTraceScope lowerStep := by
  refine ⟨⟨rfl, rfl⟩, by simp [lowerData, lowerStep], rfl, rfl, rfl,
    input_accepted, trivial, trivial, (by intro impossible; exact impossible),
    lowerProfile.query (.answer inputAnswer), rfl, ?_⟩
  exact lower_checks

def actualLowerReplacement : LowerReplacement lowerData lowerTraceScope where
  representative := id
  represents _ := rfl
  answerType := Equiv.refl _
  actualAnswer := rfl
  answerReadout _ := rfl
  finalReadout := rfl
  sameAuditRecord := rfl
  replay := by
    intro step member
    have same : step = lowerStep := by simpa [lowerData] using member
    subst step
    rfl
  sourceUsesVisible := fun _ _ _ => Or.inl rfl

theorem replacement_same_lower_answer :
    lowerData.object lowerData.final = data.object data.final := rfl

theorem actual_lower_replacement_rejected : ¬ Accepted lowerData lowerTraceScope lowerPolicy :=
  lower_replacement_rejected lowerData lowerTraceScope [0, 1] actualLowerReplacement

/-- This passes every original acceptance clause except the provenance check.
The actual policy is retained in lowerPolicy and rejects the trace. -/
def lowerPolicyWithoutProvenance : Policy lowerData :=
  { lowerPolicy with provenanceAudit := fun _ _ => True }

theorem lower_replacement_other_checks :
    Accepted lowerData lowerTraceScope lowerPolicyWithoutProvenance := by
  refine {
    typed := ⟨fun _ => trivial, ?_⟩
    finalAnswer := ⟨inputAnswer, rfl, input_accepted⟩
    finalUsed := by simp [lowerPolicyWithoutProvenance, lowerPolicy, policy, lowerData]
    bridgesAdmissible := by
      intro step member
      have same : step = lowerStep := by simpa [lowerData] using member
      subst step
      rfl
    suppressedHandled := ?_
    sourceAudit := ⟨rfl, fun node operation same => by
      change Claim.answer _ = .operation operation at same
      cases same⟩
    provenanceAudit := trivial
    replayAudit := actualLowerReplacement.replay
    thresholdAudit := ?_
    recordsChecked := ?_
    lowerUsesChecked := ?_
    hiddenBlocked := ?_ }
  · intro parent node _ hidden _
    exact False.elim (hidden.2 (Or.inl rfl))
  · intro node suppressed
    change Visibility.visible = Visibility.suppressed at suppressed
    cases suppressed
  · intro record member
    have same : record = .audit := by simpa [lowerData] using member
    subst record
    trivial
  · intro record member
    have same : record = .audit := by simpa [lowerData] using member
    subst record
    exact ⟨trivial, trivial, trivial⟩
  · intro node _
    refine ⟨rfl, input_accepted, trivial, trivial, ?_⟩
    rintro (impossible | member)
    · exact impossible
    · cases member
  · intro node hidden _
    exact False.elim (hidden.2 (Or.inl rfl))

theorem lower_trace_has_no_hidden_nodes (node : Fin 2) : ¬ Hidden lowerData lowerTraceScope node :=
  fun hidden => hidden.2 (Or.inl rfl)

/-- Pure lower negative certificates, a substantive unchanged candidate test and a defined,
inhabited replacement relation coexist with an essential descending source.
This is the declared exact-update interpretation, not an identification of
every source meaning of support descent or EssProm. -/
theorem pure_lower_audit_essentiality :
    Accepted data scope actualPolicy ∧ NativeLowerProfile.saturated lowerProfile ∧
    Strict interfaces.lower interfaces.upper ∧ EssPromAt.{u,v} 1 ∧
    ExactUpdateDescends projection (data.object 1) ∧
    (∀ node (_hidden : Hidden data scope node), ∃ same : node = 1,
      ExactUpdateDescends projection (cast (congrArg data.Object same) (data.object node))) ∧
    Nonempty (LowerReplacement lowerData lowerTraceScope) ∧
    ¬ Accepted lowerData lowerTraceScope lowerPolicy :=
  ⟨actual_accepted, native_saturated, actual_interfaces_strict, actual_essential,
    source_descends, every_hidden_operation_descends, ⟨actualLowerReplacement⟩,
    actual_lower_replacement_rejected⟩

end SixBirdsSAU.Domain.PureLowerCopyCases
end
