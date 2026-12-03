import SixBirdsSAU.Domain.NativeLowerProfileCases

/-!
The original numerical root-use problem keeps every base scalar candidate and
all four invariant answer channels. A separately declared comparison package
reports the original fixed polynomial; it is not the scalar identity package.
Actual finite-Galois sums, products, trace, norm, distinct-orbit polynomials and
fixed-field audits are retained. Submitted evidence still refers to the same
polynomial, selected root, expression and returned base-field answer.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativeGaloisCases
open Framework Framework.AuditedErasure Framework.NativeTheoryJudgment
open Polynomial GaloisRoots

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

abbrev LowerCompletion (K : Type u) [Field K] := (K → ℕ) × K × K

def lowerAudit (p : K[X]) (payload : LowerCompletion K) : Prop :=
  (∀ a, payload.1 a = 0 ↔ p.eval a = 0) ∧ payload.2.2 = p.eval payload.2.1

def lowerPackage (p : K[X]) : TheoryPackage :=
  LensDistinctions.fullPackage (fun _ : K => p)
    (fun a => (ProblemDefinitions.rootDefect p, a, p.eval a)) (lowerAudit p)

theorem lower_package_audit (p : K[X]) (a : K) :
    (lowerPackage p).auditFunctional ((lowerPackage p).completion a) :=
  ⟨ProblemDefinitions.root_defect_zero_iff p, rfl⟩

omit [IsGalois K L] in
theorem original_candidate_defects_retained (p : K[X]) (a b : K) :
    ((lowerPackage p).completion a).1 b = (ProblemDefinitions.rootUseProblem (L := L) p).lowerDefect () b := rfl

structure Operations (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] where
  orbitSum : L → L
  orbitProduct : L → L
  trace : L →ₗ[K] K
  norm : L → K
  orbitPolynomial : L → L[X]
  baseOrbitPolynomial : L → K[X]

def operations : Operations K L :=
  ⟨fun x => ∑ σ : L ≃ₐ[K] L, σ x, fun x => ∏ σ : L ≃ₐ[K] L, σ x,
    Algebra.trace K L, Algebra.norm K, GaloisRoots.orbitPolynomial (K := K), minpoly K⟩

abbrev PromotedCompletion (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :=
  (Operations K L × L) × (L × L) × K[X]

def promotedAudit (p : K[X]) (payload : PromotedCompletion K L) : Prop :=
  aeval payload.1.2 p = 0 ∧
  (∀ x : L, algebraMap K L (payload.1.1.trace x) = payload.1.1.orbitSum x ∧
    algebraMap K L (payload.1.1.norm x) = payload.1.1.orbitProduct x) ∧
  (∀ x : L, payload.1.1.orbitSum x = ∑ σ : L ≃ₐ[K] L, σ x ∧
    payload.1.1.orbitProduct x = ∏ σ : L ≃ₐ[K] L, σ x) ∧
  (∀ x : L, (payload.1.1.baseOrbitPolynomial x).map (algebraMap K L) = payload.1.1.orbitPolynomial x) ∧
  (∀ x : L, payload.1.1.orbitPolynomial x = GaloisRoots.orbitPolynomial (K := K) x) ∧
  (∀ x : L, (∃! a : K, algebraMap K L a = x) ↔ ∀ σ : L ≃ₐ[K] L, σ x = x) ∧
  payload.2.1 = (payload.1.1.orbitSum payload.1.2, payload.1.1.orbitProduct payload.1.2) ∧
  payload.2.2 = payload.1.1.baseOrbitPolynomial payload.1.2

def promotedPackage (p : K[X]) : TheoryPackage :=
  LensDistinctions.fullPackage (id : L → L)
    (fun x => ((operations (K := K) (L := L), x),
      ((∑ σ : L ≃ₐ[K] L, σ x), (∏ σ : L ≃ₐ[K] L, σ x)), minpoly K x)) (promotedAudit p)

theorem promoted_package_audit (p : K[X]) (x : L) (root : aeval x p = 0) :
    (promotedPackage (L := L) p).auditFunctional ((promotedPackage (L := L) p).completion x) :=
  ⟨root, fun x => ⟨trace_eq_sum_automorphisms (K := K) x, Algebra.norm_eq_prod_automorphisms K x⟩,
    fun _ => ⟨rfl, rfl⟩, fun x => (orbitPolynomial_eq_minpoly (K := K) x).symm,
    fun _ => rfl, fixed_scalar_unique, rfl, rfl⟩

def realization (p : K[X]) (α : L) : InterfaceRealization (ProfileTransferCases.invariantBridge p α) where
  transition := ⟨lowerPackage p, promotedPackage (L := L) p⟩
  lowerState := fun _ => (0 : K)
  promotedState := fun β => (β.val : L)
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

theorem native_package_audits (p : K[X]) (α : L)
    (states : List (ProfileTransferCases.invariantBridge p α).State) : (realization p α).packageAudits states := by
  intro β _
  exact ⟨lower_package_audit p 0, promoted_package_audit p β.val β.property⟩

theorem lower_content_iff_constant (p : K[X]) (D : K → Prop) :
    (lowerPackage p).expressiveContent D ↔ ∀ a b, D a ↔ D b := by
  change LensDistinctions.FullContent (fun _ : K => p) D ↔ _
  rw [LensDistinctions.full_content_iff_fiber_constant]
  exact ⟨fun h a b => h a b rfl, fun h a b _ => h a b⟩

theorem split_scalar_distinction_excluded (p : K[X]) (D : K → Prop) (a b : K)
    (yes : D a) (no : ¬ D b) : ¬ (lowerPackage p).expressiveContent D :=
  LensDistinctions.split_distinction_excluded (lowerPackage p) D a b rfl yes no

def sourceComparisonDeclaration (p : K[X]) : Prop :=
  (∀ a : K, (lowerPackage p).lens a = p) ∧
  (∀ D : K → Prop, (lowerPackage p).expressiveContent D ↔ ∀ a b, D a ↔ D b) ∧
  (∀ x : L, (promotedPackage (L := L) p).lens x = x) ∧
  (∀ D : L → Prop, (promotedPackage (L := L) p).expressiveContent D ↔
    LensDistinctions.FullContent (id : L → L) D)

omit [IsGalois K L] in
theorem source_comparison_declared (p : K[X]) : sourceComparisonDeclaration (L := L) p :=
  ⟨fun _ => rfl, lower_content_iff_constant p, fun _ => rfl, fun _ => Iff.rfl⟩

def descriptor : SignatureSyntax.ErasedProfile :=
  ⟨SignatureSyntaxCases.invariantSignature, SignatureSyntaxCases.invariantProfile⟩

def unsubmittedInstance (p : K[X]) (α : L) : RawInstance descriptor :=
  ⟨ProblemDefinitions.rootUseProblem p, (), ProfileTransferCases.invariantBridge p α, α,
    ProblemDefinitions.traceAnswer (K := K) α,
    selectedTypingOfRealization (SignatureSyntaxCases.invariantRealization p α) α rfl, emptySubmission _ _ _⟩

def originalInstance (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) : RawInstance descriptor :=
  { unsubmittedInstance p α with submission :=
    (ProfileTransferCases.invariantInstance p irreducible degree α β rootα rootβ different).certificate.submission }

theorem original_validated (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    (originalInstance p irreducible degree α β rootα rootβ different).Validated :=
  proof_package_submission_validated _ _ _
    (ProfileTransferCases.invariantInstance p irreducible degree α β rootα rootβ different).certificate

def bridgeScope (p : K[X]) (α : L) :=
  DeclaredInstrumentJudgment.certificateScope (ProfileTransferCases.invariantBridge p α) α
    (ProblemDefinitions.traceAnswer (K := K) α)

def bridgeInstrument (p : K[X]) (α : L) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.invariantBridge p α) :=
  { DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α
      (ProblemDefinitions.traceAnswer (K := K) α) with sourcePolicy := fun c =>
    (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α
      (ProblemDefinitions.traceAnswer (K := K) α)).sourcePolicy c ∧ sourceComparisonDeclaration (L := L) p }

omit [IsGalois K L] in
theorem bridge_checks_from_original (p : K[X]) (α : L) (c : InstrumentLicensing.Claim InvariantClaim)
    (checked : (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α
      (ProblemDefinitions.traceAnswer (K := K) α)).Checks α (bridgeScope p α) c) :
    (bridgeInstrument p α).Checks α (bridgeScope p α) c :=
  ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1,
    ⟨checked.2.2.2.2.1, source_comparison_declared p⟩, checked.2.2.2.2.2⟩

theorem original_instrument_ready (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    instrumentReady (originalInstance p irreducible degree α β rootα rootβ different)
      (bridgeScope p α) (bridgeInstrument p α) := by
  have original := registered_ready _ (original_validated p irreducible degree α β rootα rootβ different)
  exact ⟨fun field => ⟨(original.1 field).1, bridge_checks_from_original p α _ (original.1 field).2⟩,
    bridge_checks_from_original p α _ original.2⟩

def comparedStates (p : K[X]) (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) :
    List (ProfileTransferCases.invariantBridge p α).State := [⟨α, rootα⟩, ⟨β, rootβ⟩]

theorem original_comparisons_declared (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    comparisonsDeclared (originalInstance p irreducible degree α β rootα rootβ different)
      (comparedStates p α β rootα rootβ) := by
  refine ⟨⟨α, rootα⟩, by simp [comparedStates], ⟨β, rootβ⟩, by simp [comparedStates], rfl, ?_⟩
  exact different

theorem original_native_useful (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
      (realization p α) (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted :=
  (native_useful_iff _ _ _ _ _).mpr ⟨original_validated p irreducible degree α β rootα rootβ different,
    original_instrument_ready p irreducible degree α β rootα rootβ different,
    native_package_audits p α _, original_comparisons_declared p irreducible degree α β rootα rootβ different⟩

def lowerInstrument (p : K[X]) (α : L) :=
  LowerInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α)

def lowerRealization (p : K[X]) (α : L) :
    LowerInstrumentJudgment.ProfileRealization (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (LowerInstrumentJudgment.emptyScope _) (lowerInstrument p α) :=
  ⟨Equiv.refl _, LowerInstrumentJudgment.canonicalPolicyRealization _⟩

omit [IsGalois K L] in
theorem native_candidate_iff_original (p : K[X]) (α : L) (a : K) :
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (lowerInstrument p α) α) (LowerInstrumentJudgment.emptyScope _) (lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
        (lowerInstrument p α)) (.candidate a) PaperClaimStatus.accepted ↔ p.eval a = 0 :=
  (LowerInstrumentJudgment.canonical_candidate_iff _ _ (Equiv.refl _) _ _).trans (ProblemDefinitions.root_defect_zero_iff p a)

theorem original_both_instruments (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
      (realization p α) (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted ∧
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (lowerInstrument p α) α) (LowerInstrumentJudgment.emptyScope _) (lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
        (lowerInstrument p α)) (.answer (ProblemDefinitions.traceAnswer (K := K) α)) PaperClaimStatus.accepted ∧
    (∀ a : K, ¬ Claims (LowerInstrumentJudgment.context (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (lowerInstrument p α) α) (LowerInstrumentJudgment.emptyScope _) (lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
        (lowerInstrument p α)) (.candidate a) PaperClaimStatus.accepted) :=
  LowerInstrumentJudgment.validated_both_contexts (originalInstance p irreducible degree α β rootα rootβ different)
    (original_validated p irreducible degree α β rootα rootβ different) (realization p α) (comparedStates p α β rootα rootβ)
    (LowerInstrumentJudgment.emptyScope _) (lowerInstrument p α) (lowerRealization p α) rfl
    (bridgeScope p α) (bridgeInstrument p α) (original_instrument_ready p irreducible degree α β rootα rootβ different)
    (native_package_audits p α _) (original_comparisons_declared p irreducible degree α β rootα rootβ different)

omit [IsGalois K L] in
theorem original_trace_norm_readouts_retained (p : K[X]) (α x : L) :
    ((promotedPackage (L := L) p).completion x).2.1 = (ProfileTransferCases.invariantBridge p α).expression x := rfl

theorem native_strictness_and_same_return (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    Strict (fun b => (realization p α).transition.lower.lens ((realization p α).lowerState b))
      (fun b => (realization p α).transition.promoted.lens ((realization p α).promotedState b)) ∧
    (originalInstance p irreducible degree α β rootα rootβ different).bridge.returns
      (originalInstance p irreducible degree α β rootα rootβ different).typing.decodedExpression
      (originalInstance p irreducible degree α β rootα rootβ different).answer ∧
    (originalInstance p irreducible degree α β rootα rootβ different).profile.lowerNonclaims
      (originalInstance p irreducible degree α β rootα rootβ different).problem
      (originalInstance p irreducible degree α β rootα rootβ different).answer ∧
    NoOverreading (originalInstance p irreducible degree α β rootα rootβ different).bridge.permitted
      ((originalInstance p irreducible degree α β rootα rootβ different).bridge.claimed
        (originalInstance p irreducible degree α β rootα rootβ different).promoted
        (originalInstance p irreducible degree α β rootα rootβ different).answer) := by
  have sound := native_soundness _ _ _ _ _ (original_native_useful p irreducible degree α β rootα rootβ different)
  exact ⟨sound.2.2.2.1, sound.2.2.2.2.1, sound.2.2.2.2.2.1, sound.2.2.2.2.2.2⟩

def standaloneLower (p : K[X]) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile (ProblemDefinitions.rootUseProblem (L := L) p) () (lowerPackage p) (Equiv.refl _)

omit [IsGalois K L] in
theorem standalone_all_channels_retained (p : K[X]) (a : ProblemDefinitions.RootUseAnswer K L) :
    Claims (NativeLowerProfile.context (standaloneLower (L := L) p)) (NativeLowerProfile.emptyScope _)
      (standaloneLower (L := L) p).theory (NativeLowerProfile.nativeInstrument (standaloneLower (L := L) p))
      (.answer a) PaperClaimStatus.accepted ↔
      aeval a.root p = 0 ∧ ProblemDefinitions.outputAudit a.root a.output ∧ a.root ∉ Set.range (algebraMap K L) :=
  (NativeLowerProfile.numeric_native_answer_iff (ProblemDefinitions.rootUseProblem (L := L) p) ()
    (lowerPackage p) (Equiv.refl _) a).trans (ProblemDefinitions.root_answer_accepted_iff p a)

omit [IsGalois K L] in
theorem standalone_answer_agrees_with_identity_profile (p : K[X]) (a : ProblemDefinitions.RootUseAnswer K L) :
    Claims (NativeLowerProfile.context (standaloneLower (L := L) p)) (NativeLowerProfile.emptyScope _)
      (standaloneLower (L := L) p).theory (NativeLowerProfile.nativeInstrument (standaloneLower (L := L) p))
      (.answer a) PaperClaimStatus.accepted ↔
    Claims (NativeLowerProfile.context (NativeLowerProfileCases.galois (Lfield := L) p)) (NativeLowerProfile.emptyScope _)
      (NativeLowerProfileCases.galois (Lfield := L) p).theory
      (NativeLowerProfile.nativeInstrument (NativeLowerProfileCases.galois (Lfield := L) p))
      (.answer a) PaperClaimStatus.accepted :=
  (standalone_all_channels_retained p a).trans (NativeLowerProfileCases.galois_answer p a).symm

omit [IsGalois K L] in
theorem native_source_policy_declares_comparison (p : K[X]) (α : L) (c : InstrumentLicensing.Claim InvariantClaim) :
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).sourcePolicy c ↔
      (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α
        (ProblemDefinitions.traceAnswer (K := K) α)).sourcePolicy c ∧ sourceComparisonDeclaration (L := L) p := Iff.rfl

omit [IsGalois K L] in
theorem complete_bridge_policies_retained (p : K[X]) (α : L) :
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).vis = (bridgeInstrument p α).vis ∧
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).theta = (bridgeInstrument p α).theta ∧
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).bridgePolicy = (bridgeInstrument p α).bridgePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).auditPolicy = (bridgeInstrument p α).auditPolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).sourcePolicy = (bridgeInstrument p α).sourcePolicy ∧
    (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α)).nonclaimRegister = (bridgeInstrument p α).nonclaimRegister :=
  NativeTheoryJudgment.native_instrument_policies _ _

theorem splitting_native_case (p : K[X]) (irreducible : Irreducible p) (separable : p.Separable)
    (degree : 1 < p.natDegree) (splits : (p.map (algebraMap K L)).Splits) :
    ∃ (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β),
      Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
        (realization p α) (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
        (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
        .useful PaperClaimStatus.accepted := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := splitting_root_pair p separable degree splits
  exact ⟨α, β, rootα, rootβ, different, original_native_useful p irreducible degree α β rootα rootβ different⟩

def zeroNormOperations : Operations K L := { operations (K := K) (L := L) with norm := fun _ => 0 }

def zeroNormPackage (p : K[X]) : TheoryPackage :=
  { promotedPackage (L := L) p with completion := fun (x : L) =>
    ((zeroNormOperations (K := K) (L := L), x),
      ((∑ σ : L ≃ₐ[K] L, σ x), (∏ σ : L ≃ₐ[K] L, σ x)), minpoly K x) }

def zeroNormRealization (p : K[X]) (α : L) : InterfaceRealization (ProfileTransferCases.invariantBridge p α) where
  transition := ⟨lowerPackage p, zeroNormPackage (L := L) p⟩
  lowerState := fun _ => (0 : K)
  promotedState := fun β => (β.val : L)
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

omit [IsGalois K L] in
theorem zero_norm_fails_audit (p : K[X]) (x : L) :
    ¬ (zeroNormPackage (L := L) p).auditFunctional ((zeroNormPackage (L := L) p).completion x) := by
  intro audit
  have atOne := (audit.2.1 (1 : L)).2
  change algebraMap K L (0 : K) = ∏ σ : L ≃ₐ[K] L, σ (1 : L) at atOne
  simp at atOne

omit [IsGalois K L] in
/-- The failed full-record audit does not imply the scalar trace changed. -/
theorem zero_norm_retains_actual_trace (p : K[X]) (x : L) :
    ((zeroNormPackage (L := L) p).completion x).1.1.trace x = Algebra.trace K L x ∧
    ((zeroNormPackage (L := L) p).completion x).2.1.1 =
      ((promotedPackage (L := L) p).completion x).2.1.1 := ⟨rfl, rfl⟩

theorem zero_norm_blocks_useful (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    (originalInstance p irreducible degree α β rootα rootβ different).Validated ∧
    ¬ Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
      (zeroNormRealization p α) (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
      (zeroNormRealization p α).transition (NativeTheoryJudgment.nativeInstrument (zeroNormRealization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted := by
  refine ⟨original_validated p irreducible degree α β rootα rootβ different, ?_⟩
  apply failed_package_audit_blocks
  intro audits
  have bad := (audits (⟨α, rootα⟩ : (ProfileTransferCases.invariantBridge p α).State) (by simp [comparedStates])).2
  exact zero_norm_fails_audit p α bad

omit [IsGalois K L] in
theorem missing_submission_blocks_useful (p : K[X]) (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) :
    ¬ Claims (NativeTheoryJudgment.context (unsubmittedInstance p α) (realization p α)
      (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted := by
  apply missing_submission_blocks
  intro checked
  have absent := checked .saturation
  change false = true at absent
  cases absent

def withSubmission (p : K[X]) (α : L)
    (S : SubmittedCertificate (ProfileTransferCases.invariantBridge p α) α (ProblemDefinitions.traceAnswer (K := K) α)) :
    RawInstance descriptor := { unsubmittedInstance p α with submission := S }

omit [IsGalois K L] in
theorem base_root_blocks_useful (p : K[X]) (a : K) (passes : p.eval a = 0) (α β : L)
    (rootα : aeval α p = 0) (rootβ : aeval β p = 0)
    (S : SubmittedCertificate (ProfileTransferCases.invariantBridge p α) α (ProblemDefinitions.traceAnswer (K := K) α)) :
    ¬ Claims (NativeTheoryJudgment.context (withSubmission p α S) (realization p α)
      (comparedStates p α β rootα rootβ) (bridgeInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted := by
  intro licensed
  have checked := (native_useful_iff _ _ _ _ _).mp licensed
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ S checked.1
  exact W.saturation a ((ProblemDefinitions.root_defect_zero_iff p a).mpr passes)

omit [IsGalois K L] in
theorem original_passing_scalar_retained (p : K[X]) (a : K) (passes : p.eval a = 0) (α : L) :
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (lowerInstrument p α) α) (LowerInstrumentJudgment.emptyScope _) (lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
        (lowerInstrument p α)) (.candidate a) PaperClaimStatus.accepted :=
  (native_candidate_iff_original p α a).mpr passes

omit [IsGalois K L] in
theorem root_overread_blocked (p : K[X]) (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0)
    (S : SubmittedCertificate (ProfileTransferCases.invariantBridge p α) α (ProblemDefinitions.traceAnswer (K := K) α))
    (Γ : DeclaredInstrumentJudgment.Scope (ProfileTransferCases.invariantBridge p α))
    (I : DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.invariantBridge p α)) :
    ¬ Claims (NativeTheoryJudgment.context (withSubmission p α S) (realization p α)
      (comparedStates p α β rootα rootβ) I) Γ (realization p α).transition
      (NativeTheoryJudgment.nativeInstrument (realization p α) I) (.lower .rootInBase) PaperClaimStatus.accepted := by
  intro licensed
  exact licensed.1.2.2.2.2.2.1

theorem empty_comparison_ledger_blocks (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    ¬ Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
      (realization p α) [] (bridgeInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (bridgeInstrument p α))
      .useful PaperClaimStatus.accepted := NativeTheoryJudgment.empty_comparison_ledger_blocks _ _ _ _

def identityContentInstrument (p : K[X]) (α : L) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.invariantBridge p α) :=
  { bridgeInstrument p α with sourcePolicy := fun c =>
    (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α
      (ProblemDefinitions.traceAnswer (K := K) α)).sourcePolicy c ∧ (∀ D : K → Prop, (lowerPackage p).expressiveContent D) }

theorem identity_content_policy_blocks (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    (originalInstance p irreducible degree α β rootα rootβ different).Validated ∧
    ¬ Claims (NativeTheoryJudgment.context (originalInstance p irreducible degree α β rootα rootβ different)
      (realization p α) (comparedStates p α β rootα rootβ) (identityContentInstrument p α)) (bridgeScope p α)
      (realization p α).transition (NativeTheoryJudgment.nativeInstrument (realization p α) (identityContentInstrument p α))
      .useful PaperClaimStatus.accepted := by
  refine ⟨original_validated p irreducible degree α β rootα rootβ different, ?_⟩
  intro licensed
  have checks := ((native_useful_iff _ _ _ _ _).mp licensed).2.1.2
  have allContent := checks.2.2.2.2.1.2
  exact split_scalar_distinction_excluded p (fun a : K => a = 0) 0 1 rfl one_ne_zero (allContent _)

omit [IsGalois K L] in
theorem wrong_polynomial_report_fails (p q : K[X]) (different : q ≠ p) (α : L) (root : aeval α p = 0) :
    ¬ ∀ β : (ProfileTransferCases.invariantBridge p α).State,
      q = (ProfileTransferCases.invariantBridge p α).oldView β := by
  intro reports
  exact different (reports ⟨α, root⟩)

omit [IsGalois K L] in
theorem native_all_channels_retained (p : K[X]) (α : L) (a : ProblemDefinitions.RootUseAnswer K L) :
    Claims (LowerInstrumentJudgment.context (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
      (lowerInstrument p α) α) (LowerInstrumentJudgment.emptyScope _) (lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (ProfileTransferCases.invariantBridge p α) (lowerPackage p)
        (lowerInstrument p α)) (.answer a) PaperClaimStatus.accepted ↔
      aeval a.root p = 0 ∧ ProblemDefinitions.outputAudit a.root a.output ∧ a.root ∉ Set.range (algebraMap K L) :=
  (LowerInstrumentJudgment.canonical_answer_iff (ProfileTransferCases.invariantBridge p α)
    (lowerPackage p) (Equiv.refl _) α a).trans
    ⟨fun checked => (ProblemDefinitions.root_answer_accepted_iff p a).mp checked.1,
      fun audited => ⟨(ProblemDefinitions.root_answer_accepted_iff p a).mpr audited, rfl⟩⟩

theorem realRootEquation : aeval SqrtTwo.realRoot SqrtTwo.polynomial = 0 := by
  rw [← SqrtTwo.realRoot_minpoly]
  exact minpoly.aeval ℚ SqrtTwo.realRoot

theorem realConjugateRootEquation : aeval (-SqrtTwo.realRoot) SqrtTwo.polynomial = 0 := by
  simpa [SqrtTwo.polynomial] using realRootEquation

theorem realRootDistinct : SqrtTwo.realRoot ≠ -SqrtTwo.realRoot := by
  intro same
  apply SqrtTwo.root_ne_neg
  apply SqrtTwo.realEquiv.injective
  simpa only [map_neg, SqrtTwo.realEquiv_root] using same

theorem realPolynomialDegree : 1 < SqrtTwo.polynomial.natDegree := by
  norm_num [SqrtTwo.polynomial]

theorem real_sqrt_two_native_case :
    Claims (NativeTheoryJudgment.context
      (originalInstance SqrtTwo.polynomial SqrtTwo.polynomial_irreducible realPolynomialDegree
        SqrtTwo.realRoot (-SqrtTwo.realRoot) realRootEquation realConjugateRootEquation realRootDistinct)
      (realization SqrtTwo.polynomial SqrtTwo.realRoot)
      (comparedStates SqrtTwo.polynomial SqrtTwo.realRoot (-SqrtTwo.realRoot) realRootEquation realConjugateRootEquation)
      (bridgeInstrument SqrtTwo.polynomial SqrtTwo.realRoot)) (bridgeScope SqrtTwo.polynomial SqrtTwo.realRoot)
      (realization SqrtTwo.polynomial SqrtTwo.realRoot).transition
      (NativeTheoryJudgment.nativeInstrument (realization SqrtTwo.polynomial SqrtTwo.realRoot)
        (bridgeInstrument SqrtTwo.polynomial SqrtTwo.realRoot)) .useful PaperClaimStatus.accepted :=
  original_native_useful _ SqrtTwo.polynomial_irreducible realPolynomialDegree _ _
    realRootEquation realConjugateRootEquation realRootDistinct

theorem original_read_of_audited_same_root (α : L) (a : ProblemDefinitions.RootUseAnswer K L)
    (sameRoot : a.root = α) (audited : ProblemDefinitions.outputAudit a.root a.output) :
    ProfileTransferCases.invariantRead a = invariantReturn (K := K) α := by
  rcases a with ⟨x, output⟩
  change x = α at sameRoot
  subst x
  cases output with
  | trace value =>
    change algebraMap K L value = ∑ σ : L ≃ₐ[K] L, σ α at audited
    have same := (algebraMap K L).injective (audited.trans (trace_eq_sum_automorphisms (K := K) α).symm)
    subst value
    rfl
  | norm value =>
    change algebraMap K L value = ∏ σ : L ≃ₐ[K] L, σ α at audited
    have same := (algebraMap K L).injective (audited.trans (Algebra.norm_eq_prod_automorphisms K α).symm)
    subst value
    rfl
  | orbit value => rfl
  | fixed expression value => rfl

def answerCertificate (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : ProblemDefinitions.RootUseAnswer K L) (sameRoot : a.root = α)
    (audited : ProblemDefinitions.outputAudit a.root a.output)
    (supported : ProfileTransferCases.traceNormOutput a.output) :
    RepresentationProofPackage (ProfileTransferCases.invariantBridge p α) α a :=
  ProfileTransferCases.invariantTargetCertificate p irreducible degree α β rootα rootβ different
    a (original_read_of_audited_same_root α a sameRoot audited) supported
    ((ProblemDefinitions.root_answer_accepted_iff p a).mpr
      ⟨by simpa only [sameRoot] using rootα, audited,
        by simpa only [sameRoot] using root_not_base p irreducible degree α rootα⟩)

def answerInstance (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : ProblemDefinitions.RootUseAnswer K L) (sameRoot : a.root = α)
    (audited : ProblemDefinitions.outputAudit a.root a.output)
    (supported : ProfileTransferCases.traceNormOutput a.output) : RawInstance descriptor :=
  ⟨ProblemDefinitions.rootUseProblem p, (), ProfileTransferCases.invariantBridge p α, α, a,
    selectedTypingOfRealization (SignatureSyntaxCases.invariantRealization p α) α rfl,
    (answerCertificate p irreducible degree α β rootα rootβ different a sameRoot audited supported).submission⟩

theorem answer_validated (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : ProblemDefinitions.RootUseAnswer K L) (sameRoot : a.root = α)
    (audited : ProblemDefinitions.outputAudit a.root a.output)
    (supported : ProfileTransferCases.traceNormOutput a.output) :
    (answerInstance p irreducible degree α β rootα rootβ different a sameRoot audited supported).Validated :=
  proof_package_submission_validated _ _ _
    (answerCertificate p irreducible degree α β rootα rootβ different a sameRoot audited supported)

def answerBridgeScope (p : K[X]) (α : L) (a : ProblemDefinitions.RootUseAnswer K L) :=
  DeclaredInstrumentJudgment.certificateScope (ProfileTransferCases.invariantBridge p α) α a

def answerBridgeInstrument (p : K[X]) (α : L) (a : ProblemDefinitions.RootUseAnswer K L) :
    DeclaredInstrumentJudgment.InstrumentFor (ProfileTransferCases.invariantBridge p α) :=
  { DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α a with
    sourcePolicy := fun c =>
      (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α a).sourcePolicy c ∧
        sourceComparisonDeclaration (L := L) p }

omit [IsGalois K L] in
theorem answer_checks_from_original (p : K[X]) (α : L) (a : ProblemDefinitions.RootUseAnswer K L)
    (c : InstrumentLicensing.Claim InvariantClaim)
    (checked : (DeclaredInstrumentJudgment.canonicalInstrument (ProfileTransferCases.invariantBridge p α) α a).Checks
      α (answerBridgeScope p α a) c) :
    (answerBridgeInstrument p α a).Checks α (answerBridgeScope p α a) c :=
  ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1,
    ⟨checked.2.2.2.2.1, source_comparison_declared p⟩, checked.2.2.2.2.2⟩

theorem answer_instrument_ready (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : ProblemDefinitions.RootUseAnswer K L) (sameRoot : a.root = α)
    (audited : ProblemDefinitions.outputAudit a.root a.output)
    (supported : ProfileTransferCases.traceNormOutput a.output) :
    instrumentReady (answerInstance p irreducible degree α β rootα rootβ different a sameRoot audited supported)
      (answerBridgeScope p α a) (answerBridgeInstrument p α a) := by
  have original := registered_ready _ (answer_validated p irreducible degree α β rootα rootβ different a sameRoot audited supported)
  exact ⟨fun field => ⟨(original.1 field).1, answer_checks_from_original p α a _ (original.1 field).2⟩,
    answer_checks_from_original p α a _ original.2⟩

theorem trace_norm_native_useful (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : ProblemDefinitions.RootUseAnswer K L) (sameRoot : a.root = α)
    (audited : ProblemDefinitions.outputAudit a.root a.output)
    (supported : ProfileTransferCases.traceNormOutput a.output) :
    Claims (NativeTheoryJudgment.context
      (answerInstance p irreducible degree α β rootα rootβ different a sameRoot audited supported)
      (realization p α) (comparedStates p α β rootα rootβ) (answerBridgeInstrument p α a))
      (answerBridgeScope p α a) (realization p α).transition
      (NativeTheoryJudgment.nativeInstrument (realization p α) (answerBridgeInstrument p α a))
      .useful PaperClaimStatus.accepted :=
  (native_useful_iff _ _ _ _ _).mpr
    ⟨answer_validated p irreducible degree α β rootα rootβ different a sameRoot audited supported,
      answer_instrument_ready p irreducible degree α β rootα rootβ different a sameRoot audited supported,
      native_package_audits p α _, original_comparisons_declared p irreducible degree α β rootα rootβ different⟩


end SixBirdsSAU.Domain.NativeGaloisCases
end
