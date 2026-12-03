import SixBirdsSAU.Domain.NativeLowerProfileCases

/-!
The original numerical real first-jet instance is bound to the literal
polynomial quotient and the original value-only lower package. Quotient
coordinates, all polynomial derivative readouts and the actual product rule
are audited, including reconstruction of each compared native state. The
original raw submission, selected direction, point and answer are unchanged.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativeJetCases
open Framework Framework.AuditedErasure Framework.NativeTheoryJudgment
open Polynomial PolynomialJets PolynomialJets.RealDefinitions

/-- Audit the actual source operations and the state carried in the completion. -/
def promotedAudit (x : ℝ) (payload : DualAlgebraData × DualQuotient) : Prop :=
  (∀ p : ℝ[X], payload.1.standardPart (payload.1.firstJet x p) = p.eval x ∧
    payload.1.coefficient (payload.1.firstJet x p) = deriv (fun t => p.eval t) x) ∧
  (∀ z w : DualQuotient, payload.1.coefficient (z * w) =
    payload.1.standardPart z * payload.1.coefficient w +
      payload.1.coefficient z * payload.1.standardPart w) ∧
  payload.2 = normalForm (payload.1.standardPart payload.2) (payload.1.coefficient payload.2)

def promotedPackage (x : ℝ) : TheoryPackage :=
  LensDistinctions.fullPackage (id : DualQuotient → DualQuotient)
    (fun z => (dualNumberAlgebra, z)) (promotedAudit x)

theorem actual_state_reconstructed (z : DualQuotient) :
    z = normalForm (dualNumberAlgebra.standardPart z) (dualNumberAlgebra.coefficient z) := by
  apply quotientEquiv.injective
  rw [normalForm_image]
  rfl

theorem promoted_package_audit (x : ℝ) (z : DualQuotient) :
    (promotedPackage x).auditFunctional ((promotedPackage x).completion z) :=
  ⟨fun p => ⟨quotient_first_jet_value x p, quotient_first_jet_derivative x p⟩,
    coefficient_product_rule, actual_state_reconstructed z⟩

def realization (x : ℝ) : InterfaceRealization (ProfileTransferCases.coefficientBridge x) where
  transition := ⟨LowerInstrumentCases.coefficientLowerPackage x, promotedPackage x⟩
  lowerState := fun (p : ℝ[X]) => (p.eval x : ℝ)
  promotedState := fun (p : ℝ[X]) => quotientFirstJet x p
  lowerRead := Equiv.refl _
  promotedRead := quotientEquiv.toEquiv
  lowerCommutes := fun _ => rfl
  promotedCommutes := quotientFirstJet_image x

theorem native_package_audits (x : ℝ) (states : List ℝ[X]) :
    (realization x).packageAudits states := by
  intro p _
  exact ⟨LowerInstrumentCases.coefficient_package_audit x (p.eval x),
    promoted_package_audit x (quotientFirstJet x p)⟩

theorem original_generator_retained (x : ℝ) :
    quotientEquiv epsilon = (AuditedErasureCases.coefficientInstance x).promoted :=
  quotientEquiv_epsilon

theorem native_generator_nonzero_square_zero : epsilon ≠ 0 ∧ epsilon ^ 2 = 0 :=
  ⟨RealDefinitions.epsilon_ne_zero, epsilon_square_zero⟩

theorem native_readouts_match_original (x : ℝ) (p : ℝ[X]) :
    dualNumberAlgebra.standardPart ((realization x).promotedState p) =
      (AuditedErasureCases.coefficientInstance x).bridge.oldView p ∧
    dualNumberAlgebra.coefficient ((realization x).promotedState p) =
      (AuditedErasureCases.coefficientInstance x).answer p := by
  refine ⟨quotient_first_jet_value x p, ?_⟩
  change dualNumberAlgebra.coefficient (dualNumberAlgebra.firstJet x p) = p.derivative.eval x
  simpa only [p.deriv] using quotient_first_jet_derivative x p

/-- The original zero/value-equal linear polynomial supplies the strict pair. -/
def comparedStates (x : ℝ) : List ℝ[X] := [0, X - C x]

theorem original_comparisons_declared (x : ℝ) :
    comparisonsDeclared (AuditedErasureCases.coefficientInstance x) (comparedStates x) := by
  refine ⟨(0 : ℝ[X]), by simp [comparedStates], X - C x, by simp [comparedStates], ?_, ?_⟩
  · change (0 : ℝ[X]).eval x = (X - C x).eval x
    simp
  · change jet x (0 : ℝ[X]) ≠ jet x (X - C x)
    intro same
    have coefficients := congrArg (fun z : DualNumber ℝ => z.snd) same
    change (jet x (0 : ℝ[X])).snd = (jet x (X - C x)).snd at coefficients
    rw [coefficient_derivative, coefficient_derivative] at coefficients
    norm_num at coefficients

def bridgeInstrument (x : ℝ) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.coefficientBridge x) :=
  DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.coefficientBridge x)
    DualNumber.eps (derivativeAnswer x)

def bridgeScope (x : ℝ) : DeclaredInstrumentJudgment.Scope (ProfileTransferCases.coefficientBridge x) :=
  DeclaredInstrumentJudgment.certificateScope (ProfileTransferCases.coefficientBridge x)
    DualNumber.eps (derivativeAnswer x)

theorem original_instrument_ready (x : ℝ) :
    instrumentReady (AuditedErasureCases.coefficientInstance x) (bridgeScope x) (bridgeInstrument x) :=
  registered_ready _ (AuditedErasureCases.coefficient_validated x)

theorem original_native_useful (x : ℝ) :
    Claims (NativeTheoryJudgment.context (AuditedErasureCases.coefficientInstance x)
      (realization x) (comparedStates x) (bridgeInstrument x)) (bridgeScope x) (realization x).transition
      (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)) .useful
      PaperClaimStatus.accepted :=
  (native_useful_iff _ _ _ _ _).mpr ⟨AuditedErasureCases.coefficient_validated x,
    original_instrument_ready x, native_package_audits x _, original_comparisons_declared x⟩

/-- The complete declared bridge instrument survives the native lift. -/
theorem original_policies_retained (x : ℝ) :
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).vis =
      (bridgeInstrument x).vis ∧
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).theta =
      (bridgeInstrument x).theta ∧
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).bridgePolicy =
      (bridgeInstrument x).bridgePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).auditPolicy =
      (bridgeInstrument x).auditPolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).sourcePolicy =
      (bridgeInstrument x).sourcePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)).nonclaimRegister =
      (bridgeInstrument x).nonclaimRegister :=
  NativeTheoryJudgment.native_instrument_policies _ _

theorem native_strictness_and_same_return (x : ℝ) :
    Strict (fun p => (realization x).transition.lower.lens ((realization x).lowerState p))
      (fun p => (realization x).transition.promoted.lens ((realization x).promotedState p)) ∧
    (AuditedErasureCases.coefficientInstance x).bridge.returns
      (AuditedErasureCases.coefficientInstance x).typing.decodedExpression
      (AuditedErasureCases.coefficientInstance x).answer ∧
    (AuditedErasureCases.coefficientInstance x).profile.lowerNonclaims
      (AuditedErasureCases.coefficientInstance x).problem
      (AuditedErasureCases.coefficientInstance x).answer ∧
    NoOverreading (AuditedErasureCases.coefficientInstance x).bridge.permitted
      ((AuditedErasureCases.coefficientInstance x).bridge.claimed
        (AuditedErasureCases.coefficientInstance x).promoted
        (AuditedErasureCases.coefficientInstance x).answer) := by
  have sound := native_soundness _ _ _ _ _ (original_native_useful x)
  exact ⟨sound.2.2.2.1, sound.2.2.2.2.1, sound.2.2.2.2.2.1, sound.2.2.2.2.2.2⟩

theorem original_both_instruments (x : ℝ) :
    Claims (NativeTheoryJudgment.context (AuditedErasureCases.coefficientInstance x)
      (realization x) (comparedStates x) (bridgeInstrument x)) (bridgeScope x) (realization x).transition
      (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)) .useful
      PaperClaimStatus.accepted ∧
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.coefficientBridge x)
      (LowerInstrumentCases.coefficientLowerPackage x) (LowerInstrumentCases.coefficientInstrument x)
      DualNumber.eps) (LowerInstrumentJudgment.emptyScope _) (LowerInstrumentCases.coefficientLowerPackage x)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.coefficientBridge x)
        (LowerInstrumentCases.coefficientLowerPackage x) (LowerInstrumentCases.coefficientInstrument x))
      (.answer (derivativeAnswer x)) PaperClaimStatus.accepted ∧
    (∀ m : ℝ → ℝ, ¬ Claims (LowerInstrumentJudgment.context (ProfileTransferCases.coefficientBridge x)
      (LowerInstrumentCases.coefficientLowerPackage x) (LowerInstrumentCases.coefficientInstrument x)
      DualNumber.eps) (LowerInstrumentJudgment.emptyScope _) (LowerInstrumentCases.coefficientLowerPackage x)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.coefficientBridge x)
        (LowerInstrumentCases.coefficientLowerPackage x) (LowerInstrumentCases.coefficientInstrument x))
      (.candidate m) PaperClaimStatus.accepted) :=
  LowerInstrumentJudgment.validated_both_contexts (AuditedErasureCases.coefficientInstance x)
    (AuditedErasureCases.coefficient_validated x) (realization x) (comparedStates x)
    (LowerInstrumentJudgment.emptyScope _) (LowerInstrumentCases.coefficientInstrument x)
    (LowerInstrumentCases.coefficientProfileRealization x) rfl (bridgeScope x) (bridgeInstrument x)
    (original_instrument_ready x) (native_package_audits x _) (original_comparisons_declared x)

theorem standalone_lower_agrees (x : ℝ) :
    Claims (NativeLowerProfile.context (NativeLowerProfileCases.polynomial x))
      (NativeLowerProfile.emptyScope _) (realization x).transition.lower
      (NativeLowerProfile.nativeInstrument (NativeLowerProfileCases.polynomial x))
      (.answer (derivativeAnswer x)) PaperClaimStatus.accepted :=
  NativeLowerProfileCases.polynomial_answer x

/-- Wrong-point jets fail the original full polynomial comparison, already at X. -/
theorem wrong_point_cannot_match (x y : ℝ) (different : y ≠ x) :
    ¬ ∀ p : ℝ[X], quotientEquiv (quotientFirstJet y p) =
      (AuditedErasureCases.coefficientInstance x).bridge.newView p := by
  intro matching
  have atX := congrArg (fun z : DualNumber ℝ => z.fst) (matching X)
  change (quotientEquiv (quotientFirstJet y X)).fst = (jet x X).fst at atX
  rw [quotientFirstJet_image] at atX
  have equal : y = x := by simpa only [standard_part_value, eval_X] using atX
  exact different equal

/-- Change the actual coefficient operation while keeping the source quotient and lenses. -/
def wrongCoefficientData : DualAlgebraData := { dualNumberAlgebra with coefficient := 0 }

def wrongPromotedPackage (x : ℝ) : TheoryPackage :=
  { promotedPackage x with completion := fun z => (wrongCoefficientData, z) }

def wrongRealization (x : ℝ) : InterfaceRealization (ProfileTransferCases.coefficientBridge x) where
  transition := ⟨LowerInstrumentCases.coefficientLowerPackage x, wrongPromotedPackage x⟩
  lowerState := fun (p : ℝ[X]) => (p.eval x : ℝ)
  promotedState := fun (p : ℝ[X]) => (quotientFirstJet x p : DualQuotient)
  lowerRead := Equiv.refl _
  promotedRead := quotientEquiv.toEquiv
  lowerCommutes := fun _ => rfl
  promotedCommutes := quotientFirstJet_image x

theorem zero_coefficient_fails_audit (x : ℝ) (z : DualQuotient) :
    ¬ (wrongPromotedPackage x).auditFunctional ((wrongPromotedPackage x).completion z) := by
  intro audit
  have atX := (audit.1 X).2
  change (0 : ℝ) = deriv (fun t : ℝ => (X : ℝ[X]).eval t) x at atX
  simp only [eval_X, deriv_id''] at atX
  norm_num at atX

theorem wrong_coefficient_blocks_native_useful (x : ℝ) :
    (AuditedErasureCases.coefficientInstance x).Validated ∧
    ¬ Claims (NativeTheoryJudgment.context (AuditedErasureCases.coefficientInstance x)
      (wrongRealization x) (comparedStates x) (bridgeInstrument x)) (bridgeScope x)
      (wrongRealization x).transition
      (NativeTheoryJudgment.nativeInstrument (wrongRealization x) (bridgeInstrument x)) .useful
      PaperClaimStatus.accepted := by
  refine ⟨AuditedErasureCases.coefficient_validated x, ?_⟩
  apply failed_package_audit_blocks
  intro audits
  have bad := (audits (0 : ℝ[X]) (by simp [comparedStates])).2
  exact zero_coefficient_fails_audit x _ bad

theorem missing_original_submission_blocks (x : ℝ) :
    ¬ Claims (NativeTheoryJudgment.context (AuditedErasureCases.missingCoefficient x)
      (realization x) (comparedStates x) (bridgeInstrument x)) (bridgeScope x) (realization x).transition
      (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)) .useful
      PaperClaimStatus.accepted := by
  apply missing_submission_blocks
  intro checked
  have absent := checked .saturation
  change false = true at absent
  cases absent

theorem empty_comparison_ledger_blocks (x : ℝ) :
    ¬ Claims (NativeTheoryJudgment.context (AuditedErasureCases.coefficientInstance x)
      (realization x) [] (bridgeInstrument x)) (bridgeScope x) (realization x).transition
      (NativeTheoryJudgment.nativeInstrument (realization x) (bridgeInstrument x)) .useful
      PaperClaimStatus.accepted :=
  NativeTheoryJudgment.empty_comparison_ledger_blocks _ _ _ _

end SixBirdsSAU.Domain.NativeJetCases
end
