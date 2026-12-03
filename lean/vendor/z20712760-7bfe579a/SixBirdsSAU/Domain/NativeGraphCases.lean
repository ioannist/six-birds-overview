import SixBirdsSAU.Domain.NativeLowerProfileCases

/-!
The original numerical graph problem keeps every potential candidate and both
answer polarities. Its separately declared comparison lens reports local
admissibility, as the original source interface does. It is not the identity
potential package. The bridge source policy explicitly declares the comparison
family. Completion audits retain actual potential tests, quotient classes and
closed-cycle periods, with the original same-datum obstruction return.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativeGraphCases
open Framework Framework.AuditedErasure Framework.NativeTheoryJudgment
open GraphCohomology

variable {k : Type w} [Field k] {V : Type u} {E : Type v}

abbrev LowerCompletion (_G : Graph V E) :=
  (Potential V k → ℕ) × Potential V k × Cochain E k

def lowerAudit (G : Graph V E) (a : Cochain E k) (payload : LowerCompletion (k := k) G) : Prop :=
  (∀ φ, payload.1 φ = 0 ↔ coboundary (k := k) G φ = a) ∧
    payload.2.2 = coboundary (k := k) G payload.2.1

def lowerPackage (G : Graph V E) (a : Cochain E k) : TheoryPackage :=
  LensDistinctions.fullPackage (fun _ : Potential V k => ())
    (fun φ => (ProblemDefinitions.potentialDefect G a, φ, coboundary (k := k) G φ)) (lowerAudit G a)

theorem lower_package_audit (G : Graph V E) (a : Cochain E k) (φ : Potential V k) :
    (lowerPackage G a).auditFunctional ((lowerPackage G a).completion φ) :=
  ⟨ProblemDefinitions.potential_defect_zero_iff G a, rfl⟩

theorem original_candidate_defects_retained (G : Graph V E) (a : Cochain E k)
    (φ ψ : Potential V k) :
    ((lowerPackage G a).completion φ).1 ψ =
      (ProblemDefinitions.descentUseProblem G).lowerDefect a ψ := rfl

structure Operations (G : Graph V E) (k : Type w) [Field k] where
  coboundary : Potential V k →ₗ[k] Cochain E k
  classOf : Cochain E k →ₗ[k] Obstruction G k
  period : Cycle G k → Cochain E k →ₗ[k] k

def operations (G : Graph V E) : Operations G k :=
  ⟨coboundary (k := k) G, classOf (k := k) G, fun γ => γ.val⟩

abbrev PromotedCompletion (G : Graph V E) :=
  (Operations G k × Cochain E k) × (Obstruction G k × (Cycle G k → k))

def promotedAudit (G : Graph V E) (payload : PromotedCompletion (k := k) G) : Prop :=
  (∀ φ γ, payload.1.1.period γ (payload.1.1.coboundary φ) = 0) ∧
  (∀ b, payload.1.1.classOf b = 0 ↔ ∃ φ, payload.1.1.coboundary φ = b) ∧
  (∀ b, payload.1.1.classOf b = 0 ↔ ∀ γ, payload.1.1.period γ b = 0) ∧
  (∀ γ, ∃! descended : Obstruction G k →ₗ[k] k,
    descended.comp payload.1.1.classOf = payload.1.1.period γ) ∧
  payload.2 = (payload.1.1.classOf payload.1.2, fun γ => payload.1.1.period γ payload.1.2)

def promotedPackage (G : Graph V E) : TheoryPackage :=
  LensDistinctions.fullPackage (classOf (k := k) G)
    (fun b => ((operations G, b), (classOf (k := k) G b, fun γ => period γ b))) (promotedAudit G)

theorem promoted_package_audit (G : Graph V E) (b : Cochain E k) :
    (promotedPackage G).auditFunctional ((promotedPackage G).completion b) :=
  ⟨exact_zero_periods G, class_zero_iff_exact G, class_period_equivalence G,
    fun γ => universal_obstruction_audit G γ.val (fun φ => exact_zero_periods G φ γ), rfl⟩

def realization (G : Graph V E) (a : Cochain E k) :
    InterfaceRealization (ProfileTransferCases.obstructionBridge G a) where
  transition := ⟨lowerPackage G a, promotedPackage G⟩
  lowerState := fun _ => (0 : Potential V k)
  promotedState := id
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

theorem native_package_audits (G : Graph V E) (a : Cochain E k) (states : List (Cochain E k)) :
    (realization G a).packageAudits states := by
  intro b _
  exact ⟨lower_package_audit G a 0, promoted_package_audit G b⟩

/-- The declared local comparison family consists exactly of predicates with no potential dependence. -/
theorem lower_content_iff_constant (G : Graph V E) (a : Cochain E k) (D : Potential V k → Prop) :
    (lowerPackage G a).expressiveContent D ↔ ∀ φ ψ, D φ ↔ D ψ := by
  change LensDistinctions.FullContent (fun _ : Potential V k => ()) D ↔ _
  rw [LensDistinctions.full_content_iff_fiber_constant]
  exact ⟨fun h φ ψ => h φ ψ rfl, fun h φ ψ _ => h φ ψ⟩

theorem split_potential_distinction_excluded (G : Graph V E) (a : Cochain E k)
    (D : Potential V k → Prop) (φ ψ : Potential V k) (yes : D φ) (no : ¬ D ψ) :
    ¬ (lowerPackage G a).expressiveContent D :=
  LensDistinctions.split_distinction_excluded (lowerPackage G a) D φ ψ rfl yes no

def sourceComparisonDeclaration (G : Graph V E) (a : Cochain E k) : Prop :=
  (∀ φ : Potential V k, (lowerPackage G a).lens φ = ()) ∧
  (∀ D : Potential V k → Prop, (lowerPackage G a).expressiveContent D ↔ ∀ φ ψ, D φ ↔ D ψ) ∧
  (∀ b : Cochain E k, (promotedPackage G).lens b = classOf (k := k) G b) ∧
  (∀ D : Cochain E k → Prop, (promotedPackage G).expressiveContent D ↔
    LensDistinctions.FullContent (classOf (k := k) G) D)

theorem source_comparison_declared (G : Graph V E) (a : Cochain E k) :
    sourceComparisonDeclaration G a :=
  ⟨fun _ => rfl, lower_content_iff_constant G a, fun _ => rfl, fun _ => Iff.rfl⟩

def descriptor : SignatureSyntax.ErasedProfile :=
  ⟨SignatureSyntaxCases.obstructionSignature, SignatureSyntaxCases.obstructionProfile⟩

def unsubmittedInstance (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) : RawInstance descriptor :=
  ⟨ProblemDefinitions.descentUseProblem G, a, ProfileTransferCases.obstructionBridge G a, a, .inr γ,
    selectedTypingOfRealization (SignatureSyntaxCases.obstructionRealization G a) a rfl,
    emptySubmission _ _ _⟩

def originalInstance (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    RawInstance descriptor :=
  { unsubmittedInstance G a γ with
    submission := (ProfileTransferCases.obstructionInstance G a γ nonzero).certificate.submission }

theorem original_validated (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    (originalInstance G a γ nonzero).Validated :=
  proof_package_submission_validated _ _ _
    (ProfileTransferCases.obstructionInstance G a γ nonzero).certificate

def bridgeScope (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) :=
  DeclaredInstrumentJudgment.certificateScope (ProfileTransferCases.obstructionBridge G a) a (.inr γ)

/-- This registered source policy explicitly declares the coarse comparison family. -/
def bridgeInstrument (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.obstructionBridge G a) :=
  { DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a) a (.inr γ) with
    sourcePolicy := fun c =>
      (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a) a (.inr γ)).sourcePolicy c ∧
        sourceComparisonDeclaration G a }

theorem bridge_checks_from_original (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (c : InstrumentLicensing.Claim DescentClaim)
    (checked : (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a) a (.inr γ)).Checks
      a (bridgeScope G a γ) c) :
    (bridgeInstrument G a γ).Checks a (bridgeScope G a γ) c :=
  ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1,
    ⟨checked.2.2.2.2.1, source_comparison_declared G a⟩, checked.2.2.2.2.2⟩

theorem original_instrument_ready (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    instrumentReady (originalInstance G a γ nonzero) (bridgeScope G a γ) (bridgeInstrument G a γ) := by
  have original := registered_ready _ (original_validated G a γ nonzero)
  exact ⟨fun field => ⟨(original.1 field).1, bridge_checks_from_original G a γ _ (original.1 field).2⟩,
    bridge_checks_from_original G a γ _ original.2⟩

def comparedStates (a : Cochain E k) : List (Cochain E k) := [0, a]

theorem original_comparisons_declared (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    comparisonsDeclared (originalInstance G a γ nonzero) (comparedStates a) := by
  refine ⟨(0 : Cochain E k), by simp [comparedStates], a, by simp [comparedStates], rfl, ?_⟩
  change classOf (k := k) G 0 ≠ classOf (k := k) G a
  rw [map_zero]
  exact ((class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩).symm

theorem original_native_useful (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    Claims (NativeTheoryJudgment.context (originalInstance G a γ nonzero) (realization G a)
      (comparedStates a) (bridgeInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)) .useful PaperClaimStatus.accepted :=
  (native_useful_iff _ _ _ _ _).mpr ⟨original_validated G a γ nonzero,
    original_instrument_ready G a γ nonzero, native_package_audits G a _, original_comparisons_declared G a γ nonzero⟩

def lowerInstrument (G : Graph V E) (a : Cochain E k) :=
  LowerInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a)

def lowerRealization (G : Graph V E) (a : Cochain E k) :
    LowerInstrumentJudgment.ProfileRealization (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
      (LowerInstrumentJudgment.emptyScope _) (lowerInstrument G a) :=
  ⟨Equiv.refl _, LowerInstrumentJudgment.canonicalPolicyRealization _⟩

theorem native_candidate_iff_original (G : Graph V E) (a : Cochain E k) (φ : Potential V k) :
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
      (lowerInstrument G a) a) (LowerInstrumentJudgment.emptyScope _) (lowerPackage G a)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
        (lowerInstrument G a)) (.candidate φ) PaperClaimStatus.accepted ↔ coboundary (k := k) G φ = a :=
  (LowerInstrumentJudgment.canonical_candidate_iff _ _ (Equiv.refl _) _ _).trans
    (ProblemDefinitions.potential_defect_zero_iff G a φ)

theorem original_both_instruments (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    Claims (NativeTheoryJudgment.context (originalInstance G a γ nonzero) (realization G a)
      (comparedStates a) (bridgeInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)) .useful PaperClaimStatus.accepted ∧
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
      (lowerInstrument G a) a) (LowerInstrumentJudgment.emptyScope _) (lowerPackage G a)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
        (lowerInstrument G a)) (.answer (.inr γ)) PaperClaimStatus.accepted ∧
    (∀ φ : Potential V k, ¬ Claims (LowerInstrumentJudgment.context (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
      (lowerInstrument G a) a) (LowerInstrumentJudgment.emptyScope _) (lowerPackage G a)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.obstructionBridge G a) (lowerPackage G a)
        (lowerInstrument G a)) (.candidate φ) PaperClaimStatus.accepted) :=
  LowerInstrumentJudgment.validated_both_contexts (originalInstance G a γ nonzero)
    (original_validated G a γ nonzero) (realization G a) (comparedStates a)
    (LowerInstrumentJudgment.emptyScope _) (lowerInstrument G a) (lowerRealization G a) rfl
    (bridgeScope G a γ) (bridgeInstrument G a γ) (original_instrument_ready G a γ nonzero)
    (native_package_audits G a _) (original_comparisons_declared G a γ nonzero)

/-- Each original fixed-datum period actually factors through the quotient class. -/
theorem native_period_descends (G : Graph V E) (γ : Cycle G k) :
    ∃! descended : Obstruction G k →ₗ[k] k,
      ∀ b : Cochain E k, descended ((promotedPackage G).lens b) = period γ b := by
  obtain ⟨f, reads, unique⟩ := universal_obstruction_audit G γ.val (fun φ => exact_zero_periods G φ γ)
  refine ⟨f, ?_, ?_⟩
  · intro b
    exact congrArg (fun h : Cochain E k →ₗ[k] k => h b) reads
  · intro g readg
    apply unique g
    ext b
    exact readg b

theorem native_strictness_and_same_return (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    Strict (fun b => (realization G a).transition.lower.lens ((realization G a).lowerState b))
      (fun b => (realization G a).transition.promoted.lens ((realization G a).promotedState b)) ∧
    (originalInstance G a γ nonzero).bridge.returns
      (originalInstance G a γ nonzero).typing.decodedExpression (originalInstance G a γ nonzero).answer ∧
    (originalInstance G a γ nonzero).profile.lowerNonclaims
      (originalInstance G a γ nonzero).problem (originalInstance G a γ nonzero).answer ∧
    NoOverreading (originalInstance G a γ nonzero).bridge.permitted
      ((originalInstance G a γ nonzero).bridge.claimed
        (originalInstance G a γ nonzero).promoted (originalInstance G a γ nonzero).answer) := by
  have sound := native_soundness _ _ _ _ _ (original_native_useful G a γ nonzero)
  exact ⟨sound.2.2.2.1, sound.2.2.2.2.1, sound.2.2.2.2.2.1, sound.2.2.2.2.2.2⟩

theorem original_class_period_readouts_retained (G : Graph V E) (a b : Cochain E k) :
    ((promotedPackage G).completion ((realization G a).promotedState b)).2 =
      (ProfileTransferCases.obstructionBridge G a).expression b := rfl

theorem native_source_policy_declares_comparison (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (c : InstrumentLicensing.Claim DescentClaim) :
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).sourcePolicy c ↔
      (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a) a (.inr γ)).sourcePolicy c ∧
        sourceComparisonDeclaration G a := Iff.rfl

def standaloneLower (G : Graph V E) (a : Cochain E k) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile (ProblemDefinitions.descentUseProblem G) a (lowerPackage G a) (Equiv.refl _)

theorem standalone_both_polarities_retained (G : Graph V E) (a : Cochain E k) (answer : DescentAnswer G k) :
    Claims (NativeLowerProfile.context (standaloneLower G a)) (NativeLowerProfile.emptyScope _)
      (standaloneLower G a).theory (NativeLowerProfile.nativeInstrument (standaloneLower G a))
      (.answer answer) PaperClaimStatus.accepted ↔ answerPasses G a answer :=
  (NativeLowerProfile.numeric_native_answer_iff (ProblemDefinitions.descentUseProblem G) a
    (lowerPackage G a) (Equiv.refl _) answer).trans (ProblemDefinitions.descent_answer_accepted_iff G a answer)

/-- Coarse comparison visibility does not remove successful original potentials. -/
theorem actual_positive_candidate_retained (G : Graph V E) (φ : Potential V k) :
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.obstructionBridge G (coboundary (k := k) G φ))
      (lowerPackage G (coboundary (k := k) G φ)) (lowerInstrument G (coboundary (k := k) G φ))
      (coboundary (k := k) G φ)) (LowerInstrumentJudgment.emptyScope _)
      (lowerPackage G (coboundary (k := k) G φ))
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.obstructionBridge G (coboundary (k := k) G φ))
        (lowerPackage G (coboundary (k := k) G φ)) (lowerInstrument G (coboundary (k := k) G φ)))
      (.candidate φ) PaperClaimStatus.accepted :=
  (native_candidate_iff_original G _ φ).mpr rfl

def zeroPeriodOperations (G : Graph V E) : Operations G k :=
  { operations G with period := fun _ => 0 }

def zeroPeriodPackage (G : Graph V E) : TheoryPackage :=
  { promotedPackage G with completion := fun b =>
    ((zeroPeriodOperations G, b), (classOf (k := k) G b, fun γ => period γ b)) }

def zeroPeriodRealization (G : Graph V E) (a : Cochain E k) :
    InterfaceRealization (ProfileTransferCases.obstructionBridge G a) where
  transition := ⟨lowerPackage G a, zeroPeriodPackage G⟩
  lowerState := fun _ => (0 : Potential V k)
  promotedState := id
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

theorem zero_period_operation_fails_audit (G : Graph V E) (a b : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    ¬ (zeroPeriodPackage G).auditFunctional ((zeroPeriodPackage G).completion b) := by
  intro audit
  have falseZero := (audit.2.2.1 a).mpr (fun _ => rfl)
  exact nonzero falseZero

theorem zero_period_operation_blocks_useful (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    (originalInstance G a γ nonzero).Validated ∧
    ¬ Claims (NativeTheoryJudgment.context (originalInstance G a γ nonzero) (zeroPeriodRealization G a)
      (comparedStates a) (bridgeInstrument G a γ)) (bridgeScope G a γ) (zeroPeriodRealization G a).transition
      (NativeTheoryJudgment.nativeInstrument (zeroPeriodRealization G a) (bridgeInstrument G a γ))
      .useful PaperClaimStatus.accepted := by
  refine ⟨original_validated G a γ nonzero, ?_⟩
  apply failed_package_audit_blocks
  intro audits
  have bad := (audits (0 : Cochain E k) (by simp [comparedStates])).2
  exact zero_period_operation_fails_audit G a 0 ((class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩) bad

theorem missing_submission_blocks_useful (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) :
    ¬ Claims (NativeTheoryJudgment.context (unsubmittedInstance G a γ) (realization G a)
      (comparedStates a) (bridgeInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)) .useful PaperClaimStatus.accepted := by
  apply missing_submission_blocks
  intro checked
  have absent := checked .saturation
  change false = true at absent
  cases absent

def withSubmission (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (S : SubmittedCertificate (ProfileTransferCases.obstructionBridge G a) a (.inr γ)) : RawInstance descriptor :=
  { unsubmittedInstance G a γ with submission := S }

theorem exact_datum_blocks_useful (G : Graph V E) (φ : Potential V k) (γ : Cycle G k)
    (S : SubmittedCertificate (ProfileTransferCases.obstructionBridge G (coboundary (k := k) G φ))
      (coboundary (k := k) G φ) (.inr γ)) :
    ¬ Claims (NativeTheoryJudgment.context (withSubmission G (coboundary (k := k) G φ) γ S)
      (realization G (coboundary (k := k) G φ)) (comparedStates (coboundary (k := k) G φ))
      (bridgeInstrument G (coboundary (k := k) G φ) γ)) (bridgeScope G (coboundary (k := k) G φ) γ)
      (realization G (coboundary (k := k) G φ)).transition
      (NativeTheoryJudgment.nativeInstrument (realization G (coboundary (k := k) G φ))
        (bridgeInstrument G (coboundary (k := k) G φ) γ)) .useful PaperClaimStatus.accepted := by
  intro licensed
  have checked := (native_useful_iff _ _ _ _ _).mp licensed
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ S checked.1
  exact W.saturation φ ((ProblemDefinitions.potential_defect_zero_iff G _ φ).mpr rfl)

theorem empty_comparison_ledger_blocks (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    ¬ Claims (NativeTheoryJudgment.context (originalInstance G a γ nonzero) (realization G a)
      [] (bridgeInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)) .useful PaperClaimStatus.accepted :=
  NativeTheoryJudgment.empty_comparison_ledger_blocks _ _ _ _

theorem every_obstructed_datum_has_native_case (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    ∃ γ : Cycle G k, ∃ h : period γ a ≠ 0,
      Claims (NativeTheoryJudgment.context (originalInstance G a γ h) (realization G a)
        (comparedStates a) (bridgeInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
        (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ))
        .useful PaperClaimStatus.accepted := by
  obtain ⟨γ, h⟩ := nonzero_class_has_period G a nonzero
  exact ⟨γ, h, original_native_useful G a γ h⟩

theorem triangle_native_case :
    ∃ γ : Cycle triangle ℚ, ∃ h : period γ ((triangleWitness (k := ℚ)) : Cochain (Fin 3) ℚ) ≠ 0,
      Claims (NativeTheoryJudgment.context (originalInstance triangle (triangleWitness (k := ℚ)) γ h)
        (realization triangle (triangleWitness (k := ℚ))) (comparedStates (triangleWitness (k := ℚ))) (bridgeInstrument triangle (triangleWitness (k := ℚ)) γ))
        (bridgeScope triangle (triangleWitness (k := ℚ)) γ) (realization triangle (triangleWitness (k := ℚ))).transition
        (NativeTheoryJudgment.nativeInstrument (realization triangle (triangleWitness (k := ℚ)))
          (bridgeInstrument triangle (triangleWitness (k := ℚ)) γ)) .useful PaperClaimStatus.accepted :=
  every_obstructed_datum_has_native_case _ _ (triangle_h1 (k := ℚ)).2

/-- Even arbitrary metadata cannot make the original universal overread available. -/
theorem universal_overread_blocked (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (S : SubmittedCertificate (ProfileTransferCases.obstructionBridge G a) a (.inr γ))
    (Γ : DeclaredInstrumentJudgment.Scope (ProfileTransferCases.obstructionBridge G a))
    (I : DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.obstructionBridge G a)) :
    ¬ Claims (NativeTheoryJudgment.context (withSubmission G a γ S) (realization G a)
      (comparedStates a) I) Γ (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) I) (.lower .allLocalDataExact) PaperClaimStatus.accepted := by
  intro licensed
  exact licensed.1.2.2.2.2.2.1

/-- Incorrectly declaring all identity-potential distinctions is an actual policy error. -/
def identityContentInstrument (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.obstructionBridge G a) :=
  { bridgeInstrument G a γ with sourcePolicy := fun c =>
    (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.obstructionBridge G a) a (.inr γ)).sourcePolicy c ∧
      (∀ D : Potential V k → Prop, (lowerPackage G a).expressiveContent D) }

theorem identity_content_policy_blocks [Nonempty V] (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    (originalInstance G a γ nonzero).Validated ∧
    ¬ Claims (NativeTheoryJudgment.context (originalInstance G a γ nonzero) (realization G a)
      (comparedStates a) (identityContentInstrument G a γ)) (bridgeScope G a γ) (realization G a).transition
      (NativeTheoryJudgment.nativeInstrument (realization G a) (identityContentInstrument G a γ))
      .useful PaperClaimStatus.accepted := by
  refine ⟨original_validated G a γ nonzero, ?_⟩
  intro licensed
  have checks := ((native_useful_iff _ _ _ _ _).mp licensed).2.1.2
  have allContent := checks.2.2.2.2.1.2
  have distinct : (1 : Potential V k) ≠ 0 := by
    intro same
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact one_ne_zero (congrFun same v)
  exact split_potential_distinction_excluded G a (fun φ : Potential V k => φ = 0) 0 1 rfl distinct
    (allContent _)

theorem standalone_answer_agrees_with_identity_profile (G : Graph V E) (a : Cochain E k)
    (answer : DescentAnswer G k) :
    Claims (NativeLowerProfile.context (standaloneLower G a)) (NativeLowerProfile.emptyScope _)
      (standaloneLower G a).theory (NativeLowerProfile.nativeInstrument (standaloneLower G a))
      (.answer answer) PaperClaimStatus.accepted ↔
    Claims (NativeLowerProfile.context (NativeLowerProfileCases.graph G a)) (NativeLowerProfile.emptyScope _)
      (NativeLowerProfileCases.graph G a).theory (NativeLowerProfile.nativeInstrument (NativeLowerProfileCases.graph G a))
      (.answer answer) PaperClaimStatus.accepted :=
  (standalone_both_polarities_retained G a answer).trans (NativeLowerProfileCases.graph_answer G a answer).symm

theorem complete_bridge_policies_retained (G : Graph V E) (a : Cochain E k) (γ : Cycle G k) :
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).vis =
      (bridgeInstrument G a γ).vis ∧
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).theta =
      (bridgeInstrument G a γ).theta ∧
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).bridgePolicy =
      (bridgeInstrument G a γ).bridgePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).auditPolicy =
      (bridgeInstrument G a γ).auditPolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).sourcePolicy =
      (bridgeInstrument G a γ).sourcePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization G a) (bridgeInstrument G a γ)).nonclaimRegister =
      (bridgeInstrument G a γ).nonclaimRegister :=
  NativeTheoryJudgment.native_instrument_policies _ _

end SixBirdsSAU.Domain.NativeGraphCases
end
