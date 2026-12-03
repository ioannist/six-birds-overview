import SixBirdsSAU.Framework.RootSaturation
import SixBirdsSAU.Domain.PureLowerCopyCases
import SixBirdsSAU.Domain.NativePromotionCases

/-!
The original literal root problem instantiates constructive saturation
reflection. Mathematical non-descent and strictness are derived before full
answer acceptance, whose original nonclaim register itself requires
non-descent. Native packages, submitted evidence and both instruments are
retained. Pure-source syntax and the full endomap candidate binding are
substantive hypotheses; the copy and restricted-candidate controls separate
them from acceptance and declared-candidate saturation alone.
-/
noncomputable section
namespace SixBirdsSAU.Domain.RootSaturationCases
open Framework Framework.RootSaturation ImaginaryDefinitions

theorem iterate_two {X : Type u} (operation : X → X) :
    operation^[2] = operation ∘ operation := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Function.iterate_add, Function.iterate_one]

def originalBinding : EndomapBinding literalContext where
  arity := 2
  target := reversal
  candidate := id
  candidateEquation lower := by
    rw [iterate_two]
    exact halfStep_pass_iff lower
  answerEquation answer passes := by
    change returnDefect answer = 0 at passes
    have good : returnPasses answer := by
      by_cases good : returnPasses answer
      · exact good
      · simp [returnDefect, good] at passes
    exact good.2

def squareExpression : Expression := .compose .source .source

def sixthExpression : Expression :=
  .compose squareExpression (.compose squareExpression squareExpression)

theorem original_candidate_binding (lower : RealShadow → RealShadow) :
    CandidatePasses literalProfile () (originalBinding.candidate lower) ↔
      lower^[2] = reversal := originalBinding.candidateEquation lower

theorem original_square_selected (operation : Phase → Phase) :
    literalContext.expression operation = squareExpression.evaluate operation := rfl

theorem original_numeric_return : AnswerPasses literalProfile () rootAnswer := by
  change returnDefect rootAnswer = 0
  have good : returnPasses rootAnswer := ⟨square_descends, rfl⟩
  simp [returnDefect, good]

/-- Only raw mathematical return and its numerical test supply this result.
Neither original answer nonclaims nor a submitted non-descent field is used. -/
theorem original_derived_non_descent : literalContext.NonDesc quarterTurn :=
  saturation_forces_non_descent originalBinding squareExpression 1 quarterTurn rootAnswer
    rfl rfl shadow_surjective literalProfile_saturated square_descends original_numeric_return

theorem original_derived_strictness : Strict literalContext.shadow literalContext.promotedView :=
  non_descent_forces_retained_strictness quarterTurn original_derived_non_descent
    (fun _ _ same => congrArg (fun state => shadow (quarterTurn state)) same)

/-- Original acceptance is reconstructed after deriving its nonclaim field.
The separate imaginary nonmembership obligation remains the original proof. -/
theorem original_accepted_after_derivation :
    ProfileAcceptedAnswer literalProfile () rootAnswer :=
  ⟨rfl, original_numeric_return, rfl, square_descends,
    original_derived_non_descent, imaginary_not_real_shadow⟩

theorem original_audited_return : literalContext.AuditedReturn quarterTurn rootAnswer :=
  ⟨square_descends, original_accepted_after_derivation, literal_audit_passes⟩

theorem original_derived_root_profile : RootProfile.At literalContext quarterTurn rootAnswer 2 :=
  root_profile_from_saturation originalBinding squareExpression 1 quarterTurn rootAnswer
    (by decide) rfl rfl shadow_surjective literalProfile_saturated original_audited_return

def originalDerivedCertificate : ProofPackage literalContext quarterTurn rootAnswer :=
  certificate_from_saturation originalBinding squareExpression 1 quarterTurn rootAnswer
    (by decide) rfl rfl shadow_surjective literalProfile_saturated original_audited_return
    (fun _ _ same => congrArg (fun state => shadow (quarterTurn state)) same)

theorem quarter_four_identity : quarterTurn^[4] = id := by
  funext state
  obtain ⟨phase, rfl⟩ := phaseEquiv.surjective state
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  simp only [quarterTurn_conjugacy]
  cases phase <;> rfl

/-- These are pointwise selections at the original quarter-turn. The
original expression function and its square audit are not replaced. -/
theorem original_selected_power_family (multiple : Nat) :
    literalContext.expression quarterTurn = quarterTurn^[4 * multiple + 2] := by
  rw [Function.iterate_add, Function.iterate_mul, quarter_four_identity,
    Function.iterate_id, iterate_two]
  rfl

theorem original_sixth_selected :
    literalContext.expression quarterTurn = sixthExpression.evaluate quarterTurn := by
  rw [sixthExpression.evaluate_power]
  exact original_selected_power_family 1

theorem original_sixth_derived_profile : RootProfile.At literalContext quarterTurn rootAnswer 6 :=
  root_profile_from_saturation originalBinding sixthExpression 3 quarterTurn rootAnswer
    (by decide) rfl original_sixth_selected shadow_surjective
    literalProfile_saturated original_audited_return

theorem original_derived_power_family (multiple : Nat) :
    RootProfile.At literalContext quarterTurn rootAnswer (4 * multiple + 2) :=
  RootProfile.from_certificate originalDerivedCertificate _ (by omega)
    (original_selected_power_family multiple)

/-- A hypothetical lower representative reflects through the sixth
composition into the cube candidate, whose square is the sixth power. -/
theorem sixth_return_reflects_cube (operation : Phase → Phase) (answer : RootCompositeAnswer)
    (selected : literalContext.expression operation = sixthExpression.evaluate operation)
    (returned : literalContext.Desc operation answer)
    (passes : AnswerPasses literalProfile () answer) (lower : RealShadow → RealShadow)
    (commutes : ∀ state, shadow (operation state) = lower (shadow state)) :
    CandidatePasses literalProfile () (lower^[3]) :=
  candidate_from_descending_composite originalBinding sixthExpression 3 operation answer
    rfl selected shadow_surjective returned passes lower commutes

def derivedInstance : AuditedErasure.RawInstance NativeTheoryCases.originalDescriptor :=
  ⟨literalProfile, (), LicensedCases.imaginaryContext, quarterTurn, rootAnswer,
    AuditedErasure.selectedTypingOfRealization SignatureSyntaxCases.literalRootRealization quarterTurn rfl,
    (updateRepresentationCertificate originalDerivedCertificate).submission⟩

theorem derived_instance_validated : derivedInstance.Validated :=
  proof_package_submission_validated _ _ _ (updateRepresentationCertificate originalDerivedCertificate)

theorem derived_instance_is_original : derivedInstance = NativeTheoryCases.originalInstance := rfl

/-- Native package audits use the newly derived non-descent law. -/
theorem original_derived_package_audits (states : List Phase) :
    NativeTheoryCases.imaginaryRealization.packageAudits states := by
  intro state _
  refine ⟨?_, square_descends, original_derived_non_descent⟩
  intro lower passing
  exact literalProfile_saturated lower passing

theorem original_derived_native_license :
    Claims (NativeTheoryJudgment.context derivedInstance NativeTheoryCases.imaginaryRealization
      NativeTheoryCases.comparedStates DeclaredInstrumentCases.imaginaryInstrument)
      (DeclaredInstrumentJudgment.certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
      NativeTheoryCases.imaginaryRealization.transition
      (NativeTheoryJudgment.nativeInstrument NativeTheoryCases.imaginaryRealization
        DeclaredInstrumentCases.imaginaryInstrument) .useful PaperClaimStatus.accepted := by
  apply (NativeTheoryJudgment.native_useful_iff _ _ _ _ _).mpr
  exact ⟨derived_instance_validated,
    NativeTheoryJudgment.registered_ready derivedInstance derived_instance_validated,
    original_derived_package_audits _,
    NativeTheoryJudgment.complete_ledger_comparisons derivedInstance derived_instance_validated
      _ NativeTheoryCases.compared_states_complete⟩

theorem original_derived_full_native_validation :
    (NativePromotionBridge.numericRaw derivedInstance NativeTheoryCases.imaginaryRealization
      (Equiv.refl _)).Validated
      (NativePromotionBridge.numericDeclaration derivedInstance NativeTheoryCases.imaginaryRealization
        (Equiv.refl _) NativeTheoryCases.comparedStates
        (DeclaredInstrumentJudgment.certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
        DeclaredInstrumentCases.imaginaryInstrument) :=
  (NativePromotionBridge.numeric_useful_preserved _ _ _ _ _ _).mpr original_derived_native_license

/-- The genuine negative answer admits the original equation binding. Its
actual copy expression, rather than its answer polarity, fails pure syntax. -/
def pureCopyBinding : EndomapBinding
    (PureLowerCopyCases.copyContext PureLowerCopyCases.inputAnswer) where
  arity := 2
  target := reversal
  candidate := id
  candidateEquation lower := by
    rw [iterate_two]
    exact PureLowerCopyCases.candidate_pass_iff lower
  answerEquation answer passes := by
    classical
    change PureLowerCopyCases.answerDefect answer = 0 at passes
    by_cases matching : answer.datum = reversal
    · exact matching
    · simp [PureLowerCopyCases.answerDefect, PureLowerCopyCases.problemDefect, matching] at passes

/-- Every pure source expression at identity is identity, whereas the
accepted copy expression actually applies its separately declared input. -/
theorem pure_lower_copy_has_no_source_expression (expression : Expression) :
    (PureLowerCopyCases.copyContext PureLowerCopyCases.inputAnswer).expression
      PureLowerCopyCases.sourceOperation ≠ expression.evaluate PureLowerCopyCases.sourceOperation := by
  intro same
  have identity : expression.evaluate PureLowerCopyCases.sourceOperation = id :=
    expression.evaluate_identity
  rw [identity] at same
  have scalar := congrArg (fun operation : PureLowerCopyCases.State → PureLowerCopyCases.State =>
    (operation (realEquiv Cases.Imaginary.Y3.pos, false)).1.val) same
  change (- (1 : ℝ)) = 1 at scalar
  norm_num at scalar

/-- An explicitly restricted candidate class can be saturated even when
a genuine lower solution exists. Syntax alone cannot supply its binding. -/
def restrictedProfile : LowerProblemProfile := by
  classical
  exact {
  LowerTheory := RealShadow
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => {lower : RealShadow → RealShadow // lower^[2] ≠ id}
  Answer := fun _ => RealShadow → RealShadow
  Defect := fun _ => Nat
  lowerDefect := fun _ candidate => if candidate.val^[2] = id then 0 else 1
  answerDefect := fun _ answer => if answer = id then 0 else 1
  lowerEvaluation := fun _ defect => defect = 0
  visibleOrBridged := fun _ _ => True
  sourcePolicy := fun _ _ => True
  auditPolicy := fun _ _ => True
  lowerNonclaims := fun _ _ => True }

def restrictedContext : UpdateContext restrictedProfile () where
  State := RealShadow
  Lower := RealShadow
  PromotedView := RealShadow
  Claim := Unit
  Source := Unit
  shadow := id
  promotedView := id
  expression operation := operation ∘ operation
  lowerReturn := id
  available _ := True
  permitted _ := True
  claimed _ _ _ := False
  declaredSources _ := True
  usedSources _ _ _ := False
  admissible _ := True
  gate _ _ := .pass

theorem restricted_candidates_saturated : ProfileSaturated restrictedProfile () := by
  classical
  intro candidate pass
  change (if candidate.val^[2] = id then 0 else 1) = (0 : Nat) at pass
  have absent : candidate.val^[2] ≠ id := candidate.property
  simp only [if_neg absent] at pass
  norm_num at pass

theorem restricted_identity_accepted :
    ProfileAcceptedAnswer restrictedProfile () (id : RealShadow → RealShadow) := by
  classical
  refine ⟨trivial, ?_, trivial, trivial, trivial⟩
  change (if (id : RealShadow → RealShadow) = id then 0 else 1) = (0 : Nat)
  simp

theorem restricted_identity_audited_return :
    restrictedContext.AuditedReturn (id : RealShadow → RealShadow) id := by
  refine ⟨fun _ => rfl, restricted_identity_accepted, trivial, rfl, ?_, ?_, ?_⟩
  · intro _ impossible; exact False.elim impossible
  · intro _ _; trivial
  · intro _ impossible; exact False.elim impossible

theorem restricted_identity_source_descends :
    ExactUpdateDescends restrictedContext.shadow (id : RealShadow → RealShadow) :=
  ⟨id, fun _ => rfl⟩

theorem restricted_square_selected :
    restrictedContext.expression (id : RealShadow → RealShadow) =
      squareExpression.evaluate (id : RealShadow → RealShadow) := rfl

theorem restricted_profile_has_no_identity_root_binding :
    ¬ ∃ binding : EndomapBinding restrictedContext, binding.arity = 2 ∧ binding.target = id := by
  rintro ⟨binding, arity, target⟩
  apply restricted_candidates_saturated (binding.candidate id)
  apply (binding.candidateEquation id).mpr
  rw [arity, Function.iterate_id, target]

theorem restricted_profile_has_no_endomap_binding : ¬ Nonempty (EndomapBinding restrictedContext) := by
  rintro ⟨binding⟩
  have target := binding.answerEquation id restricted_identity_accepted.2.1
  change (id : RealShadow → RealShadow) = binding.target at target
  apply restricted_candidates_saturated (binding.candidate id)
  apply (binding.candidateEquation id).mpr
  rw [Function.iterate_id, target]

/-- A non-surjective observation sees only the fixed zero shadow. The full
original candidate class stays saturated, but identity now has a return
to reversal on the observed image under this separately declared context. -/
def collapsedContext : UpdateContext literalProfile () where
  State := Unit
  Lower := RealShadow
  PromotedView := Unit
  Claim := Unit
  Source := Unit
  shadow _ := realEquiv Cases.Imaginary.Y3.zero
  promotedView := id
  expression operation := operation ∘ operation
  lowerReturn answer := answer.lower
  available _ := True
  permitted _ := True
  claimed _ _ _ := False
  declaredSources _ := True
  usedSources _ _ _ := False
  admissible _ := True
  gate _ _ := .pass

def collapsedBinding : EndomapBinding collapsedContext where
  arity := originalBinding.arity
  target := originalBinding.target
  candidate := originalBinding.candidate
  candidateEquation := originalBinding.candidateEquation
  answerEquation := originalBinding.answerEquation

theorem collapsed_square_selected :
    collapsedContext.expression (id : Unit → Unit) = squareExpression.evaluate (id : Unit → Unit) := rfl

theorem collapsed_identity_return : collapsedContext.Desc (id : Unit → Unit) rootAnswer := by
  intro _
  apply Subtype.ext
  change (0 : ℝ) = -0
  norm_num

theorem collapsed_identity_descends :
    ExactUpdateDescends collapsedContext.shadow (id : Unit → Unit) := ⟨id, fun _ => rfl⟩

theorem collapsed_identity_audited_return : collapsedContext.AuditedReturn (id : Unit → Unit) rootAnswer := by
  refine ⟨collapsed_identity_return, original_accepted_after_derivation,
    trivial, rfl, ?_, ?_, ?_⟩
  · intro _ impossible; exact False.elim impossible
  · intro _ _; trivial
  · intro _ impossible; exact False.elim impossible

theorem collapsed_shadow_not_surjective : ¬ Function.Surjective collapsedContext.shadow := by
  intro onto
  obtain ⟨state, same⟩ := onto (realEquiv Cases.Imaginary.Y3.pos)
  have scalar := congrArg Subtype.val same
  change (0 : ℝ) = 1 at scalar
  norm_num at scalar

theorem collapsed_control :
    ProfileSaturated literalProfile () ∧ AnswerPasses literalProfile () rootAnswer ∧
    collapsedContext.AuditedReturn (id : Unit → Unit) rootAnswer ∧
    ExactUpdateDescends collapsedContext.shadow (id : Unit → Unit) ∧
    ¬ Function.Surjective collapsedContext.shadow :=
  ⟨literalProfile_saturated, original_numeric_return, collapsed_identity_audited_return,
    collapsed_identity_descends, collapsed_shadow_not_surjective⟩

/-- The same half-step candidate test with a separately declared one-step
return constructor. The selected update is the descending half-turn; this
is not the original square context or its operation/answer matching gate. -/
def oneStepContext : UpdateContext literalProfile () where
  State := Phase
  Lower := RealShadow
  PromotedView := Phase
  Claim := Unit
  Source := Unit
  shadow := shadow
  promotedView := id
  expression := id
  lowerReturn answer := answer.lower
  available _ := True
  permitted _ := True
  claimed _ _ _ := False
  declaredSources _ := True
  usedSources _ _ _ := False
  admissible _ := True
  gate _ _ := .pass

def oneStepBinding : EndomapBinding oneStepContext where
  arity := originalBinding.arity
  target := originalBinding.target
  candidate := originalBinding.candidate
  candidateEquation := originalBinding.candidateEquation
  answerEquation := originalBinding.answerEquation

def halfTurn : Phase → Phase := quarterTurn ∘ quarterTurn

theorem one_step_source_selected : oneStepContext.expression halfTurn = Expression.source.evaluate halfTurn := rfl

theorem half_turn_descends : ExactUpdateDescends oneStepContext.shadow halfTurn :=
  ⟨reversal, square_descends⟩

theorem one_step_audited_return : oneStepContext.AuditedReturn halfTurn rootAnswer := by
  refine ⟨square_descends, original_accepted_after_derivation, trivial, rfl, ?_, ?_, ?_⟩
  · intro _ impossible; exact False.elim impossible
  · intro _ _; trivial
  · intro _ impossible; exact False.elim impossible

theorem one_step_degree_not_divisible : ¬ ∃ multiplicity,
    Expression.source.degree = oneStepBinding.arity * multiplicity := by
  rintro ⟨multiplicity, matching⟩
  change 1 = 2 * multiplicity at matching
  omega

theorem one_step_control :
    ProfileSaturated literalProfile () ∧ oneStepContext.AuditedReturn halfTurn rootAnswer ∧
    Function.Surjective oneStepContext.shadow ∧
    ExactUpdateDescends oneStepContext.shadow halfTurn ∧
    ¬ ∃ multiplicity, Expression.source.degree = oneStepBinding.arity * multiplicity :=
  ⟨literalProfile_saturated, one_step_audited_return, shadow_surjective,
    half_turn_descends, one_step_degree_not_divisible⟩

/-- The original mathematical problem, source, return, policies and gate
with only the promoted observation reduced to its lower shadow. -/
def reducedViewContext : UpdateContext literalProfile () :=
  { literalContext with PromotedView := RealShadow, promotedView := shadow }

def reducedViewBinding : EndomapBinding reducedViewContext where
  arity := originalBinding.arity
  target := originalBinding.target
  candidate := originalBinding.candidate
  candidateEquation := originalBinding.candidateEquation
  answerEquation := originalBinding.answerEquation

theorem reduced_view_not_strict : ¬ Strict reducedViewContext.shadow reducedViewContext.promotedView := by
  rintro ⟨first, second, same, different⟩
  exact different same

theorem reduced_view_does_not_retain : ¬ ∀ first second,
    reducedViewContext.promotedView first = reducedViewContext.promotedView second →
      reducedViewContext.shadow (quarterTurn first) = reducedViewContext.shadow (quarterTurn second) := by
  intro retains
  exact reduced_view_not_strict
    (non_descent_forces_retained_strictness (context := reducedViewContext)
      quarterTurn original_derived_non_descent retains)

theorem reduced_view_control :
    ProfileSaturated literalProfile () ∧ reducedViewContext.AuditedReturn quarterTurn rootAnswer ∧
    Function.Surjective reducedViewContext.shadow ∧ reducedViewContext.NonDesc quarterTurn ∧
    ¬ Strict reducedViewContext.shadow reducedViewContext.promotedView :=
  ⟨literalProfile_saturated, original_audited_return, shadow_surjective,
    original_derived_non_descent, reduced_view_not_strict⟩

end SixBirdsSAU.Domain.RootSaturationCases
end
