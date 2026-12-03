import SixBirdsSAU.Framework.LowerInstrumentJudgment

/-!
Standalone lower profiles store native packages and all six typed policies,
without requiring promotion. An actual equivalence binds the source carrier.
Numerical coherence and promotion compatibility are separate component laws;
no desired native acceptance judgment is supplied as a premise.
-/
namespace SixBirdsSAU.Framework.NativeLowerProfile

structure Data where
  LowerCarrier : Type u
  Problem : Type v
  Candidate : Problem → Type w
  Answer : Problem → Type x
  Defect : Problem → Type y
  candidateDefect : (p : Problem) → Candidate p → Defect p
  answerDefect : (p : Problem) → Answer p → Defect p
  evalTheta : (p : Problem) → Defect p → Prop
  nonclaims : (p : Problem) → Answer p → Prop

inductive Query (D : Data) (p : D.Problem) where
  | candidate (s : D.Candidate p)
  | answer (a : D.Answer p)

def Data.defect (D : Data) (p : D.Problem) : Query D p → D.Defect p
  | .candidate s => D.candidateDefect p s
  | .answer a => D.answerDefect p a

def Data.passes (D : Data) (p : D.Problem) (query : Query D p) : Prop :=
  D.evalTheta p (D.defect p query)

structure Policies (D : Data) (p : D.Problem) where
  Bridge : Type z
  vis : Query D p → Visibility
  theta : Query D p → Prop
  bridgePolicy : Bridge → Prop
  auditPolicy : Query D p → Prop
  sourcePolicy : Query D p → Prop
  nonclaimRegister : Query D p → Prop

/-- Source label `def:sau-lower-profile`: the actual native tuple. -/
structure Profile where
  theory : TheoryPackage
  data : Data
  carrier : data.LowerCarrier ≃ theory.Carrier
  problem : data.Problem
  instrument : Instrument
  instrumentTheory : instrument.Theory
  theoryRead : instrument.Theory → TheoryPackage
  theoryLaw : theoryRead instrumentTheory = theory
  query : Query data problem → instrument.Claim
  bridgeReturns : instrument.Bridge → data.Answer problem → Prop

variable (F : Profile)

/-- The whole declared instrument, including content outside these queries. -/
def nativeInstrument : Instrument := F.instrument

def Profile.vis (F : Profile) (query : Query F.data F.problem) : Visibility :=
  F.instrument.vis (F.query query)

def Profile.theta (F : Profile) (query : Query F.data F.problem) : Prop :=
  F.instrument.theta (F.query query)

def Profile.sourcePolicy (F : Profile) (query : Query F.data F.problem) : Prop :=
  F.instrument.sourcePolicy (F.query query)

def Profile.auditPolicy (F : Profile) (query : Query F.data F.problem) : Prop :=
  F.instrument.auditPolicy (F.query query)

def Profile.nonclaimRegister (F : Profile) (query : Query F.data F.problem) : Prop :=
  F.instrument.nonclaimRegister (F.query query)

/-- Actual returns and declared audits support visibility records. -/
structure Scope where
  bridges : List F.instrument.Bridge
  records : F.instrument.Bridge → F.data.Answer F.problem → Prop
  recordsSound : ∀ b a, records b a → F.bridgeReturns b a ∧ F.auditPolicy (.answer a)

def visibilityPasses (Γ : Scope F) (a : F.data.Answer F.problem) : Prop :=
  F.vis (.answer a) = .visible ∨
    ∃ b ∈ Γ.bridges, F.instrument.bridgePolicy b ∧ Γ.records b a

def candidatePasses (s : F.data.Candidate F.problem) : Prop :=
  F.data.passes F.problem (.candidate s)

def saturated : Prop := ∀ s, ¬ candidatePasses F s

def candidateChecks (s : F.data.Candidate F.problem) : Prop :=
  F.vis (.candidate s) = .visible ∧ F.theta (.candidate s) ∧
    F.sourcePolicy (.candidate s) ∧ F.auditPolicy (.candidate s) ∧
    ¬ F.nonclaimRegister (.candidate s)

def answerChecks (Γ : Scope F) (a : F.data.Answer F.problem) : Prop :=
  visibilityPasses F Γ a ∧ F.theta (.answer a) ∧
    F.sourcePolicy (.answer a) ∧ F.auditPolicy (.answer a) ∧
    ¬ F.nonclaimRegister (.answer a)

def acceptedAnswer (Γ : Scope F) (a : F.data.Answer F.problem) : Prop :=
  F.data.passes F.problem (.answer a) ∧ answerChecks F Γ a ∧ F.data.nonclaims F.problem a

/-- Threshold/nonclaim agreement is a component law, not assumed acceptance. -/
structure Coherence : Prop where
  threshold : ∀ query, F.theta query ↔ F.data.passes F.problem query
  nonclaims : ∀ a, (¬ F.nonclaimRegister (.answer a)) ↔ F.data.nonclaims F.problem a

def context : ClaimContext := by
  let TheoryType : Type _ := TheoryPackage
  have _selected : TheoryType := F.theory
  let InstrumentType : Type _ := Instrument
  have _declared : InstrumentType := nativeInstrument F
  exact {
    Gamma := Scope F
    Theory := TheoryType
    Instrument := InstrumentType
    Claim := Query F.data F.problem
    accepts Γ theory instrument query := theory = F.theory ∧ instrument = nativeInstrument F ∧
      match query with
      | .candidate s => candidatePasses F s ∧ candidateChecks F s
      | .answer a => acceptedAnswer F Γ a }

theorem native_answer_iff (Γ : Scope F) (a : F.data.Answer F.problem) :
    Claims (context F) Γ F.theory (nativeInstrument F) (.answer a) PaperClaimStatus.accepted ↔
      acceptedAnswer F Γ a :=
  ⟨fun accepted => accepted.1.2.2, fun accepted => ⟨⟨rfl, rfl, accepted⟩, rfl⟩⟩

theorem coherent_answer_iff (Γ : Scope F) (R : Coherence F) (a : F.data.Answer F.problem) :
    acceptedAnswer F Γ a ↔
      AcceptedAnswer (visibilityPasses F Γ) (fun a => F.data.passes F.problem (.answer a))
        (fun a => F.sourcePolicy (.answer a))
        (fun a => F.auditPolicy (.answer a)) (F.data.nonclaims F.problem) a := by
  constructor
  · rintro ⟨threshold, ⟨visible, _, source, audit, _⟩, nonclaims⟩
    exact ⟨visible, threshold, source, audit, nonclaims⟩
  · rintro ⟨visible, threshold, source, audit, nonclaims⟩
    exact ⟨threshold, ⟨visible, (R.threshold _).mpr threshold, source, audit,
      (R.nonclaims a).mpr nonclaims⟩, nonclaims⟩

theorem threshold_saturation_iff (R : Coherence F) :
    (∀ s, ¬ F.theta (.candidate s)) ↔ saturated F := by
  constructor
  · intro absent s passes
    exact absent s ((R.threshold _).mpr passes)
  · intro absent s passes
    exact absent s ((R.threshold _).mp passes)

theorem saturation_blocks_candidate (Γ : Scope F) (sat : saturated F)
    (s : F.data.Candidate F.problem) :
    ¬ Claims (context F) Γ F.theory (nativeInstrument F) (.candidate s) PaperClaimStatus.accepted :=
  fun accepted => sat s accepted.1.2.2.1

theorem threshold_failure_blocks_answer (Γ : Scope F) (a : F.data.Answer F.problem)
    (failure : ¬ F.data.passes F.problem (.answer a)) :
    ¬ Claims (context F) Γ F.theory (nativeInstrument F) (.answer a) PaperClaimStatus.accepted :=
  fun accepted => failure accepted.1.2.2.1

theorem bridged_answer_has_return (Γ : Scope F) (a : F.data.Answer F.problem)
    (hidden : F.vis (.answer a) ≠ .visible) (accepted : acceptedAnswer F Γ a) :
    ∃ b ∈ Γ.bridges, F.instrument.bridgePolicy b ∧ F.bridgeReturns b a ∧
      F.auditPolicy (.answer a) := by
  rcases accepted.2.1.1 with visible | ⟨b, member, permission, record⟩
  · exact False.elim (hidden visible)
  · exact ⟨b, member, permission, Γ.recordsSound b a record⟩

theorem native_policies :
    (nativeInstrument F).vis = F.instrument.vis ∧
    (nativeInstrument F).theta = F.instrument.theta ∧
    (nativeInstrument F).bridgePolicy = F.instrument.bridgePolicy ∧
    (nativeInstrument F).auditPolicy = F.instrument.auditPolicy ∧
    (nativeInstrument F).sourcePolicy = F.instrument.sourcePolicy ∧
    (nativeInstrument F).nonclaimRegister = F.instrument.nonclaimRegister :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem carrier_inhabited [Nonempty F.data.LowerCarrier] : Nonempty F.theory.Carrier :=
by
  obtain ⟨z⟩ := (inferInstance : Nonempty F.data.LowerCarrier)
  exact ⟨F.carrier z⟩

def emptyScope : Scope F := ⟨[], fun _ _ => False, fun _ _ wrong => False.elim wrong⟩

/-- Denying every bridge does not withdraw direct visible answer content. -/
def denyBridges : Profile :=
  { F with instrument := { F.instrument with bridgePolicy := fun _ => False } }

/-- A metadata ablation keeps the original problem and numerical defect. -/
def permissiveMetadata : Profile :=
  { F with instrument := {
      F.instrument with
      vis := fun _ => .visible
      theta := fun _ => True
      bridgePolicy := fun _ => True
      sourcePolicy := fun _ => True
      auditPolicy := fun _ => True
      nonclaimRegister := fun _ => False } }

theorem permissive_answer_checks (a : F.data.Answer F.problem) :
    answerChecks (permissiveMetadata F) (emptyScope _) a :=
  ⟨Or.inl rfl, True.intro, True.intro, True.intro, not_false⟩


theorem visible_answer_survives_bridge_denial (Γ : Scope F) (a : F.data.Answer F.problem)
    (visible : F.vis (.answer a) = .visible) (accepted : acceptedAnswer F Γ a) :
    acceptedAnswer (denyBridges F) (emptyScope _) a :=
  ⟨accepted.1, ⟨Or.inl visible, accepted.2.1.2⟩, accepted.2.2⟩

theorem hidden_answer_missing_records_blocks (a : F.data.Answer F.problem)
    (hidden : F.vis (.answer a) ≠ .visible) :
    ¬ acceptedAnswer F (emptyScope F) a := by
  intro accepted
  rcases accepted.2.1.1 with visible | ⟨_, member, _⟩
  · exact hidden visible
  · cases member

theorem wrong_theory_rejected (Γ : Scope F) (other : TheoryPackage)
    (different : other ≠ F.theory) (query : Query F.data F.problem) :
    ¬ Claims (context F) Γ other (nativeInstrument F) query PaperClaimStatus.accepted :=
  fun accepted => different accepted.1.1


/-- Remove the legacy theory/instrument type placeholders from numerical data. -/
def numericData (P : LowerProblemProfile) : Data where
  LowerCarrier := P.LowerTheory
  Problem := P.Problem
  Candidate := P.Candidate
  Answer := P.Answer
  Defect := P.Defect
  candidateDefect := P.lowerDefect
  answerDefect := P.answerDefect
  evalTheta := P.lowerEvaluation
  nonclaims := P.lowerNonclaims

/-- Turn the six typed query policies into an actual complete instrument. -/
def Policies.toInstrument {D : Data} {p : D.Problem} (I : Policies D p) (T : TheoryPackage) : Instrument := by
  let TheoryType : Type _ := TheoryPackage
  have _selected : TheoryType := T
  exact {
    Theory := TheoryType
    Claim := Query D p
    Bridge := I.Bridge
    vis := I.vis
    theta := I.theta
    bridgePolicy := I.bridgePolicy
    sourcePolicy := I.sourcePolicy
    auditPolicy := I.auditPolicy
    nonclaimRegister := I.nonclaimRegister }

/-- A canonical standalone profile declares no return bridges. -/
noncomputable def numericProfile (P : LowerProblemProfile) (p : P.Problem)
    (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) : Profile := by
  classical
  let policies : Policies (numericData P) p := {
    Bridge := Empty
    vis := fun query => match query with
      | .candidate _ => .visible
      | .answer a => if P.visibleOrBridged p a then .visible else .outside
    theta := fun query => (numericData P).passes p query
    bridgePolicy := fun b => Empty.elim b
    sourcePolicy := fun query => match query with
      | .candidate _ => True
      | .answer a => P.sourcePolicy p a
    auditPolicy := fun query => match query with
      | .candidate _ => True
      | .answer a => P.auditPolicy p a
    nonclaimRegister := fun query => match query with
      | .candidate _ => False
      | .answer a => ¬ P.lowerNonclaims p a }
  exact {
    theory := T
    data := numericData P
    carrier := carrier
    problem := p
    instrument := policies.toInstrument T
    instrumentTheory := T
    theoryRead := id
    theoryLaw := rfl
    query := id
    bridgeReturns := fun b => Empty.elim b }

theorem numeric_coherence (P : LowerProblemProfile) (p : P.Problem)
    (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) :
    Coherence (numericProfile P p T carrier) :=
  ⟨fun _ => Iff.rfl, fun _ => Classical.not_not⟩

theorem numeric_answer_iff (P : LowerProblemProfile) (p : P.Problem)
    (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) (a : Ans0 P p) :
    acceptedAnswer (numericProfile P p T carrier) (emptyScope _) a ↔ ProfileAcceptedAnswer P p a := by
  classical
  rw [coherent_answer_iff _ _ (numeric_coherence P p T carrier)]
  simp [AcceptedAnswer, ProfileAcceptedAnswer, visibilityPasses, emptyScope, numericProfile,
    numericData, Data.passes, Data.defect, AnswerPasses, EvalTheta0,
    Profile.vis, Profile.sourcePolicy, Profile.auditPolicy, Policies.toInstrument]

theorem numeric_saturation_iff (P : LowerProblemProfile) (p : P.Problem)
    (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) :
    saturated (numericProfile P p T carrier) ↔ ProfileSaturated P p := Iff.rfl

/-- Queries preserve candidate/answer typing under an explicit bijection. -/
def legacyQuery {P : LowerProblemProfile} {p : P.Problem} :
    Query (numericData P) p → LowerInstrumentJudgment.Claim P p
  | .candidate s => .candidate s
  | .answer a => .answer a

def queryEquiv (P : LowerProblemProfile) (p : P.Problem) :
    Query (numericData P) p ≃ LowerInstrumentJudgment.Claim P p where
  toFun := legacyQuery
  invFun := fun query => match query with
    | .candidate s => .candidate s
    | .answer a => .answer a
  left_inv := fun query => by cases query <;> rfl
  right_inv := fun query => by cases query <;> rfl

/-- Reuse actual I0 policies and returns, without choosing a promoted update. -/
def promotionProfile {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (I : LowerInstrumentJudgment.InstrumentFor B) : Profile where
  theory := T
  data := numericData P
  carrier := carrier
  problem := p
  instrument := LowerInstrumentJudgment.nativeInstrument B T I
  instrumentTheory := T
  theoryRead := id
  theoryLaw := rfl
  query := legacyQuery
  bridgeReturns U a := B.returns (B.expression U) a ∧ B.AuditPasses U a

/-- Record transport retains original returns and checks the selected I0 audit. -/
def promotionScope {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (Γ : LowerInstrumentJudgment.Scope B) (I : LowerInstrumentJudgment.InstrumentFor B)
    (audit : ∀ U a, Γ.records U a → I.auditPolicy (.answer a)) :
    Scope (promotionProfile B T carrier I) where
  bridges := Γ.bridges
  records := Γ.records
  recordsSound := fun U a record => ⟨Γ.recordsSound U a record, audit U a record⟩

theorem promotion_coherence {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (Γ : LowerInstrumentJudgment.Scope B) (I : LowerInstrumentJudgment.InstrumentFor B)
    (R : LowerInstrumentJudgment.PolicyRealization B Γ I) :
    Coherence (promotionProfile B T carrier I) := by
  refine ⟨?_, R.nonclaims⟩
  intro query
  cases query with
  | candidate s => exact R.candidateThreshold s
  | answer a => exact R.answerThreshold a

theorem promotion_answer_iff {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (Γ : LowerInstrumentJudgment.Scope B) (I : LowerInstrumentJudgment.InstrumentFor B)
    (R : LowerInstrumentJudgment.PolicyRealization B Γ I)
    (audit : ∀ U a, Γ.records U a → I.auditPolicy (.answer a)) (a : Ans0 P p) :
    acceptedAnswer (promotionProfile B T carrier I) (promotionScope B T carrier Γ I audit) a ↔
      ProfileAcceptedAnswer P p a := by
  rw [coherent_answer_iff _ _ (promotion_coherence B T carrier Γ I R)]
  change AcceptedAnswer (LowerInstrumentJudgment.VisibilityPasses B Γ I)
    (AnswerPasses P p) (fun a => I.sourcePolicy (.answer a))
    (fun a => I.auditPolicy (.answer a)) (P.lowerNonclaims p) a ↔ ProfileAcceptedAnswer P p a
  unfold AcceptedAnswer ProfileAcceptedAnswer AcceptedAnswer
  simp only [R.visibility a, R.source a, R.audit a]

theorem promotion_native_instrument {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (I : LowerInstrumentJudgment.InstrumentFor B) :
    nativeInstrument (promotionProfile B T carrier I) =
      LowerInstrumentJudgment.nativeInstrument B T I := rfl


theorem numeric_native_answer_iff (P : LowerProblemProfile) (p : P.Problem)
    (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) (a : Ans0 P p) :
    Claims (context (numericProfile P p T carrier)) (emptyScope _) T
      (nativeInstrument (numericProfile P p T carrier)) (.answer a) PaperClaimStatus.accepted ↔
      ProfileAcceptedAnswer P p a :=
  (native_answer_iff (numericProfile P p T carrier) (emptyScope _) a).trans
    (numeric_answer_iff P p T carrier a)

theorem promotion_native_answer_iff {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage)
    (Γ : LowerInstrumentJudgment.Scope B) (I : LowerInstrumentJudgment.InstrumentFor B)
    (R : LowerInstrumentJudgment.ProfileRealization B T Γ I)
    (audit : ∀ U a, Γ.records U a → I.auditPolicy (.answer a)) (a : Ans0 P p) :
    Claims (context (promotionProfile B T R.lowerCarrier I))
      (promotionScope B T R.lowerCarrier Γ I audit) T
      (nativeInstrument (promotionProfile B T R.lowerCarrier I)) (.answer a) PaperClaimStatus.accepted ↔
      ProfileAcceptedAnswer P p a :=
  (native_answer_iff (promotionProfile B T R.lowerCarrier I)
    (promotionScope B T R.lowerCarrier Γ I audit) a).trans
      (promotion_answer_iff B T R.lowerCarrier Γ I R.policies audit a)

/-- The selected-bridge judgment adds its explicit permission to lower acceptance. -/
theorem promotion_selected_iff {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (T : TheoryPackage)
    (Γ : LowerInstrumentJudgment.Scope B) (I : LowerInstrumentJudgment.InstrumentFor B)
    (R : LowerInstrumentJudgment.ProfileRealization B T Γ I)
    (audit : ∀ U a, Γ.records U a → I.auditPolicy (.answer a)) (U : B.Structure) (a : Ans0 P p) :
    (Claims (context (promotionProfile B T R.lowerCarrier I))
      (promotionScope B T R.lowerCarrier Γ I audit) T
      (nativeInstrument (promotionProfile B T R.lowerCarrier I)) (.answer a) PaperClaimStatus.accepted ∧
      I.bridgePolicy U) ↔
    Claims (LowerInstrumentJudgment.context B T I U) Γ T
      (LowerInstrumentJudgment.nativeInstrument B T I) (.answer a) PaperClaimStatus.accepted := by
  rw [promotion_native_answer_iff B T Γ I R audit a,
    LowerInstrumentJudgment.native_answer_iff B T Γ I R U a]


end SixBirdsSAU.Framework.NativeLowerProfile
