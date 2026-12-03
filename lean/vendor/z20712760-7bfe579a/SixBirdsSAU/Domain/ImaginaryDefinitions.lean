import SixBirdsSAU.Domain.ComplexPhase

noncomputable section
namespace SixBirdsSAU.Domain.ImaginaryDefinitions
open Framework Cases.Imaginary

local instance : Fintype Y3 where
  elems := {Y3.neg, Y3.zero, Y3.pos}
  complete y := by cases y <;> simp

local instance : Fintype C4 where
  elems := {C4.one, C4.i, C4.negOne, C4.negI}
  complete z := by cases z <;> simp

/-- The literal real carrier in the source, including its zero state. -/
abbrev RealShadow := {y : ℝ // y = -1 ∨ y = 0 ∨ y = 1}

/-- The literal four complex phases, before any optional linear completion. -/
abbrev Phase := {z : ℂ // z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I}

def realValue : Y3 → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def realState (y : Y3) : RealShadow :=
  ⟨realValue y, by cases y <;> simp [realValue]⟩

theorem realState_bijective : Function.Bijective realState := by
  constructor
  · intro a b same
    have scalar := congrArg Subtype.val same
    cases a <;> cases b <;> try rfl
    all_goals norm_num [realState, realValue] at scalar
  · rintro ⟨y, hy⟩
    rcases hy with rfl | rfl | rfl
    · exact ⟨Y3.neg, rfl⟩
    · exact ⟨Y3.zero, rfl⟩
    · exact ⟨Y3.pos, rfl⟩

def realEquiv : Y3 ≃ RealShadow := Equiv.ofBijective realState realState_bijective

@[simp] theorem realEquiv_apply (y : Y3) : realEquiv y = realState y := rfl

def phaseState (z : C4) : Phase :=
  ⟨ComplexPhase.phase z, by cases z <;> simp [ComplexPhase.phase]⟩

theorem phaseState_bijective : Function.Bijective phaseState := by
  constructor
  · intro a b same
    exact ComplexPhase.phase_injective (congrArg Subtype.val same)
  · rintro ⟨z, hz⟩
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨C4.one, rfl⟩
    · exact ⟨C4.i, rfl⟩
    · exact ⟨C4.negOne, rfl⟩
    · exact ⟨C4.negI, rfl⟩

def phaseEquiv : C4 ≃ Phase := Equiv.ofBijective phaseState phaseState_bijective

@[simp] theorem phaseEquiv_apply (z : C4) : phaseEquiv z = phaseState z := rfl

instance : Finite RealShadow := Finite.of_equiv Y3 realEquiv
instance : Finite Phase := Finite.of_equiv C4 phaseEquiv

theorem realShadow_card : Nat.card RealShadow = 3 := by
  rw [Nat.card_congr realEquiv.symm, Nat.card_eq_fintype_card]
  decide

theorem phase_card : Nat.card Phase = 4 := by
  rw [Nat.card_congr phaseEquiv.symm, Nat.card_eq_fintype_card]
  decide

def reversal (y : RealShadow) : RealShadow := ⟨-y.val, by
  rcases y.property with h | h | h <;> rw [h] <;> norm_num⟩

def quarterTurn (z : Phase) : Phase := ⟨Complex.I * z.val, by
  rcases z.property with h | h | h | h <;> rw [h] <;> norm_num⟩

def shadow (z : Phase) : RealShadow := ⟨z.val.re, by
  rcases z.property with h | h | h | h <;> rw [h] <;> norm_num⟩

@[simp] theorem reversal_conjugacy (y : Y3) :
    reversal (realEquiv y) = realEquiv (lowerReversal y) := by
  apply Subtype.ext
  cases y <;> simp [reversal, realEquiv, realState, realValue, lowerReversal]

@[simp] theorem quarterTurn_conjugacy (z : C4) :
    quarterTurn (phaseEquiv z) = phaseEquiv (Cases.Imaginary.quarterTurn z) := by
  apply Subtype.ext
  exact (ComplexPhase.phase_step z).symm

@[simp] theorem shadow_conjugacy (z : C4) :
    shadow (phaseEquiv z) = realEquiv (realShadow z) := by
  apply Subtype.ext
  cases z <;> simp [shadow, phaseEquiv, phaseState, ComplexPhase.phase,
    realEquiv, realState, realValue, realShadow]

theorem shadow_surjective : Function.Surjective shadow := by
  intro y
  obtain ⟨lower, rfl⟩ := realEquiv.surjective y
  obtain ⟨phase, matchesLower⟩ := realShadow_surjective lower
  refine ⟨phaseEquiv phase, ?_⟩
  rw [shadow_conjugacy, matchesLower]

/-- Exact source defect, over every endomap of the literal three-state carrier. -/
def halfStepDefect (H : RealShadow → RealShadow) : ℕ := by
  classical
  exact if H ∘ H = reversal then 0 else 1

structure RealShadowLayerData where
  reversal : RealShadow → RealShadow
  defect : (RealShadow → RealShadow) → ℕ
  passThreshold : ℕ

def realShadowLayer : RealShadowLayerData := ⟨reversal, halfStepDefect, 0⟩

theorem no_half_step : ¬ ∃ H : RealShadow → RealShadow, H ∘ H = reversal := by
  rintro ⟨H, square⟩
  apply lem_imag_no_same_layer_root
  let h : Y3 → Y3 := fun y => realEquiv.symm (H (realEquiv y))
  refine ⟨h, fun y => ?_⟩
  apply realEquiv.injective
  have point := congrFun square (realEquiv y)
  simp only [h, Equiv.apply_symm_apply]
  exact point.trans (reversal_conjugacy y)

theorem halfStepDefect_one (H : RealShadow → RealShadow) :
    realShadowLayer.defect H = 1 := by
  have cannot : H ∘ H ≠ reversal := fun root => no_half_step ⟨H, root⟩
  simp [realShadowLayer, halfStepDefect, cannot]

theorem halfStep_pass_iff (H : RealShadow → RealShadow) :
    realShadowLayer.defect H = realShadowLayer.passThreshold ↔ H ∘ H = reversal := by
  classical
  simp [realShadowLayer, halfStepDefect]

structure PhaseCarrierData where
  update : Phase → Phase
  shadow : Phase → RealShadow
  expression : (Phase → Phase) → Phase → Phase

def fourPhaseCarrier : PhaseCarrierData := ⟨quarterTurn, shadow, fun U => U ∘ U⟩

theorem square_descends :
    ∀ z : Phase, shadow (quarterTurn (quarterTurn z)) = reversal (shadow z) := by
  intro z
  obtain ⟨c, rfl⟩ := phaseEquiv.surjective z
  simp only [quarterTurn_conjugacy, shadow_conjugacy, reversal_conjugacy]
  exact congrArg realEquiv (lem_imag_G2_descends c)

theorem quarter_does_not_descend :
    ¬ ∃ lower : RealShadow → RealShadow, ∀ z : Phase,
      shadow (quarterTurn z) = lower (shadow z) := by
  rintro ⟨lower, descends⟩
  apply lem_imag_G_nondescends
  refine ⟨fun y => realEquiv.symm (lower (realEquiv y)), fun c => ?_⟩
  apply realEquiv.injective
  simpa only [quarterTurn_conjugacy, shadow_conjugacy, Equiv.apply_symm_apply]
    using descends (phaseEquiv c)

theorem literal_strictness : Strict shadow (id : Phase → Phase) := by
  refine ⟨phaseEquiv C4.i, phaseEquiv C4.negI, ?_, ?_⟩
  · simp only [shadow_conjugacy]
    rfl
  · exact fun equal => (by decide : C4.i ≠ C4.negI) (phaseEquiv.injective equal)

theorem imaginary_not_real_shadow :
    ¬ ∃ y : RealShadow, (y.val : ℂ) = (phaseEquiv C4.i).val := by
  rintro ⟨y, same⟩
  have imaginary := congrArg Complex.im same
  norm_num [phaseEquiv, phaseState, ComplexPhase.phase] at imaginary

/-- Multiplication by i does not preserve the actual embedded real-shadow carrier. -/
theorem quarter_not_real_shadow_endomap :
    ¬ ∀ y : RealShadow, ∃ t : RealShadow, (t.val : ℂ) = Complex.I * (y.val : ℂ) := by
  intro preserves
  obtain ⟨t, same⟩ := preserves (realEquiv Y3.pos)
  have imaginary := congrArg Complex.im same
  norm_num [realEquiv, realState, realValue] at imaginary

structure RootCompositeAnswer where
  operation : Phase → Phase
  lower : RealShadow → RealShadow

def returnPasses (a : RootCompositeAnswer) : Prop :=
  (∀ z, shadow (a.operation (a.operation z)) = a.lower (shadow z)) ∧ a.lower = reversal

def returnDefect (a : RootCompositeAnswer) : ℕ := by
  classical
  exact if returnPasses a then 0 else 1

/-- Saturated candidates and audited root/composite answers keep distinct actual domains. -/
def literalProfile : LowerProblemProfile where
  LowerTheory := RealShadow
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => RealShadow → RealShadow
  Answer := fun _ => RootCompositeAnswer
  Defect := fun _ => ℕ
  lowerDefect := fun _ => halfStepDefect
  answerDefect := fun _ => returnDefect
  lowerEvaluation := fun _ d => d = 0
  visibleOrBridged := fun _ a => a.lower = reversal
  sourcePolicy := fun _ a => a.operation = quarterTurn
  auditPolicy := fun _ a => ∀ z, shadow (a.operation (a.operation z)) = a.lower (shadow z)
  lowerNonclaims := fun _ a =>
    (¬ ∃ lower : RealShadow → RealShadow, ∀ z,
      shadow (a.operation z) = lower (shadow z)) ∧
    (¬ ∃ y : RealShadow, (y.val : ℂ) = (phaseEquiv C4.i).val)

def rootAnswer : RootCompositeAnswer := ⟨quarterTurn, reversal⟩

inductive PhaseClaim where
  | squareDescends
  | quarterDescends
  | imaginaryIsRealState
  | quarterPreservesRealCarrier
  deriving DecidableEq

def claimMeaning : PhaseClaim → Prop
  | .squareDescends => ∀ z, shadow (quarterTurn (quarterTurn z)) = reversal (shadow z)
  | .quarterDescends => ∃ lower : RealShadow → RealShadow, ∀ z,
      shadow (quarterTurn z) = lower (shadow z)
  | .imaginaryIsRealState => ∃ y : RealShadow, (y.val : ℂ) = (phaseEquiv C4.i).val
  | .quarterPreservesRealCarrier => ∀ y : RealShadow, ∃ t : RealShadow,
      (t.val : ℂ) = Complex.I * (y.val : ℂ)

/-- A concrete mathematical instrument with actual visibility and nonclaim policies. -/
def imaginaryInstrument : Instrument where
  Theory := RealShadowLayerData
  Claim := PhaseClaim
  Bridge := Phase → Phase
  vis c := match c with
    | .squareDescends => .visible
    | .quarterDescends => .suppressed
    | .imaginaryIsRealState => .outside
    | .quarterPreservesRealCarrier => .outside
  theta := claimMeaning
  bridgePolicy U := U = quarterTurn
  auditPolicy c := c = .squareDescends
  sourcePolicy c := c = .squareDescends
  nonclaimRegister c := c ≠ .squareDescends

def literalContext : UpdateContext literalProfile () := by
  classical
  exact {
    State := Phase
    Lower := RealShadow
    PromotedView := Phase
    Claim := PhaseClaim
    Source := RootSource
    shadow := shadow
    promotedView := id
    expression := fun U => U ∘ U
    lowerReturn := fun a => a.lower
    available := imaginaryInstrument.theta
    permitted := imaginaryInstrument.auditPolicy
    claimed := fun _ _ c => c = .squareDescends
    declaredSources := fun source =>
      source = .finitePhaseComputation ∨ source = .lowerReversalLaw
    usedSources := fun _ _ source =>
      source = .finitePhaseComputation ∨ source = .lowerReversalLaw
    admissible := imaginaryInstrument.bridgePolicy
    gate := fun U a => if U = quarterTurn ∧ a.operation = U ∧ a.lower = reversal
      then .pass else .fail }

theorem literalProfile_saturated : ProfileSaturated literalProfile () := by
  intro H pass
  change halfStepDefect H = 0 at pass
  have one := halfStepDefect_one H
  change halfStepDefect H = 1 at one
  rw [one] at pass
  cases pass

theorem rootAnswer_accepted : ProfileAcceptedAnswer literalProfile () rootAnswer := by
  refine ⟨rfl, ?_, rfl, square_descends, quarter_does_not_descend, imaginary_not_real_shadow⟩
  change returnDefect rootAnswer = 0
  have pass : returnPasses rootAnswer := ⟨square_descends, rfl⟩
  simp [returnDefect, pass]

theorem literal_audit_passes : literalContext.AuditPasses quarterTurn rootAnswer := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [literalContext, rootAnswer]
  · intro c claimed
    change c = .squareDescends at claimed
    subst c
    exact square_descends
  · intro source used
    exact used
  · intro c claimed
    exact claimed

/-- Every witness concerns the same literal carriers, operation and returned answer. -/
def literalCertificate : ProofPackage literalContext quarterTurn rootAnswer where
  saturation := literalProfile_saturated
  strictness := literal_strictness
  nonDescent := quarter_does_not_descend
  auditedDescent := ⟨square_descends, rootAnswer_accepted, literal_audit_passes⟩
  resolution := rootAnswer_accepted
  audit := literal_audit_passes

/-- The concrete promotion tuple retains all source fields and named operations. -/
structure PromotionBridgeData where
  lowerLayer : RealShadowLayerData
  promotedLayer : PhaseCarrierData
  instrument : Instrument
  quotient : Phase → RealShadow
  lowerInterface : Phase → RealShadow
  promotedInterface : Phase → Phase
  operation : Phase → Phase
  expression : (Phase → Phase) → Phase → Phase
  admissible : (Phase → Phase) → Prop
  auditGate : (Phase → Phase) → RootCompositeAnswer → PaperGateStatus
  lowerClaims : PhaseClaim → Prop
  nonclaimRegister : PhaseClaim → Prop
  answer : RootCompositeAnswer

def promotionBridge : PromotionBridgeData where
  lowerLayer := realShadowLayer
  promotedLayer := fourPhaseCarrier
  instrument := imaginaryInstrument
  quotient := shadow
  lowerInterface := shadow
  promotedInterface := id
  operation := quarterTurn
  expression := fun U => U ∘ U
  admissible := imaginaryInstrument.bridgePolicy
  auditGate := literalContext.gate
  lowerClaims := imaginaryInstrument.auditPolicy
  nonclaimRegister := imaginaryInstrument.nonclaimRegister
  answer := rootAnswer

theorem promotionBridge_certificate :
    SAU literalContext promotionBridge.operation promotionBridge.answer := ⟨literalCertificate⟩

/-- The actual output has the source reversal, commuting square, and non-descending generator. -/
theorem promotionBridge_return_audit :
    promotionBridge.answer.lower = reversal ∧
    (∀ z, promotionBridge.quotient
      (promotionBridge.expression promotionBridge.operation z) =
        promotionBridge.answer.lower (promotionBridge.quotient z)) ∧
    (¬ ∃ lower : RealShadow → RealShadow, ∀ z,
      promotionBridge.quotient (promotionBridge.operation z) = lower (promotionBridge.quotient z)) :=
  ⟨rfl, square_descends, quarter_does_not_descend⟩

/-- The gate aligns the operation, answer operation and actual lower reversal. -/
theorem literal_gate_sound (U : Phase → Phase) (a : RootCompositeAnswer)
    (passing : literalContext.gate U a = PaperGateStatus.pass) :
    U = quarterTurn ∧ a.operation = quarterTurn ∧ a.lower = reversal := by
  classical
  have matching : U = quarterTurn ∧ a.operation = U ∧ a.lower = reversal := by
    by_cases h : U = quarterTurn ∧ a.operation = U ∧ a.lower = reversal
    · exact h
    · simp [literalContext, h] at passing
  exact ⟨matching.1, matching.2.1.trans matching.1, matching.2.2⟩

theorem identity_has_no_certificate (a : RootCompositeAnswer) :
    ¬ SAU literalContext (id : Phase → Phase) a := by
  rintro ⟨certificate⟩
  exact certificate.nonDescent ⟨id, fun _ => rfl⟩

theorem false_quarter_claim_blocked :
    promotionBridge.nonclaimRegister .quarterDescends ∧
    ¬ imaginaryInstrument.theta .quarterDescends ∧
    ¬ literalContext.claimed quarterTurn rootAnswer .quarterDescends := by
  exact ⟨(by decide : PhaseClaim.quarterDescends ≠ .squareDescends),
    quarter_does_not_descend, (by decide : PhaseClaim.quarterDescends ≠ .squareDescends)⟩

theorem false_real_state_claim_blocked :
    promotionBridge.nonclaimRegister .imaginaryIsRealState ∧
    ¬ imaginaryInstrument.theta .imaginaryIsRealState ∧
    ¬ literalContext.claimed quarterTurn rootAnswer .imaginaryIsRealState := by
  exact ⟨(by decide : PhaseClaim.imaginaryIsRealState ≠ .squareDescends),
    imaginary_not_real_shadow, (by decide : PhaseClaim.imaginaryIsRealState ≠ .squareDescends)⟩

theorem accepted_answer_does_not_recover_half_step :
    ¬ ∃ recover : RootCompositeAnswer → (RealShadow → RealShadow),
      ∀ a, returnDefect a = 0 → halfStepDefect (recover a) = 0 := by
  rintro ⟨recover, preserves⟩
  have pass : returnDefect rootAnswer = 0 := rootAnswer_accepted.2.1
  have impossible := preserves rootAnswer pass
  have one := halfStepDefect_one (recover rootAnswer)
  change halfStepDefect (recover rootAnswer) = 1 at one
  rw [one] at impossible
  cases impossible

theorem false_carrier_preservation_claim_blocked :
    promotionBridge.nonclaimRegister .quarterPreservesRealCarrier ∧
    ¬ imaginaryInstrument.theta .quarterPreservesRealCarrier ∧
    ¬ literalContext.claimed quarterTurn rootAnswer .quarterPreservesRealCarrier := by
  exact ⟨(by decide : PhaseClaim.quarterPreservesRealCarrier ≠ .squareDescends),
    quarter_not_real_shadow_endomap, (by decide : PhaseClaim.quarterPreservesRealCarrier ≠ .squareDescends)⟩

theorem permitted_claim_visible_and_true (c : PhaseClaim)
    (permitted : promotionBridge.lowerClaims c) :
    imaginaryInstrument.vis c = Visibility.visible ∧ imaginaryInstrument.theta c ∧
      imaginaryInstrument.sourcePolicy c ∧ ¬ promotionBridge.nonclaimRegister c := by
  change c = .squareDescends at permitted
  subst c
  exact ⟨rfl, square_descends, rfl, not_not.mpr rfl⟩

theorem literal_gate_iff_fixed_return (U : Phase → Phase) (a : RootCompositeAnswer) :
    literalContext.gate U a = PaperGateStatus.pass ↔ U = quarterTurn ∧ a = rootAnswer := by
  constructor
  · intro passing
    obtain ⟨update, operation, lower⟩ := literal_gate_sound U a passing
    refine ⟨update, ?_⟩
    rcases a with ⟨op, low⟩
    change op = quarterTurn at operation
    change low = reversal at lower
    subst op
    subst low
    rfl
  · rintro ⟨rfl, rfl⟩
    simp [literalContext, rootAnswer]

theorem literal_gate_audited_return (U : Phase → Phase) (a : RootCompositeAnswer)
    (passing : literalContext.gate U a = PaperGateStatus.pass) :
    literalContext.AuditedReturn U a := by
  obtain ⟨rfl, rfl⟩ := (literal_gate_iff_fixed_return U a).mp passing
  exact literalCertificate.auditedDescent

/-- The source case certificate is constructed for the declared mathematical
instrument, with accepted output and usefulness in that same context. -/
theorem imaginary_sau_certificate :
    ValSAU literalCertificate ∧
    SAU literalContext promotionBridge.operation promotionBridge.answer ∧
    Useful literalContext ∧
    ProfileAcceptedAnswer literalProfile () promotionBridge.answer ∧
    literalContext.AuditedReturn promotionBridge.operation promotionBridge.answer ∧
    imaginaryInstrument.vis .squareDescends = Visibility.visible ∧
    imaginaryInstrument.theta .squareDescends ∧
    ¬ promotionBridge.nonclaimRegister .squareDescends := by
  obtain ⟨saturated, accepted, strict, hidden, returned, useful⟩ :=
    certificate_soundness literalCertificate
  exact ⟨literalCertificate.validated, ⟨literalCertificate⟩, useful,
    accepted, returned, rfl, square_descends, not_not.mpr rfl⟩

end SixBirdsSAU.Domain.ImaginaryDefinitions
end
