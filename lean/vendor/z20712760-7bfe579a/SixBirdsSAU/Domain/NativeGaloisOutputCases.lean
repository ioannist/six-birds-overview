import SixBirdsSAU.Domain.NativeGaloisCases

/-!
Each query uses its actual upstairs expression and embeds the returned value of
that same channel. In particular the orbit polynomial and fixed expression are
never projected onto an unrelated trace/norm pair. Fixed queries retain their
entire function, even when two functions agree at the selected root. The typed
primitive interpretation is a semantic interpreter and evaluates at every input;
this does not establish full symbolic erasure of its mathematical parameters.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativeGaloisOutputCases
open Framework Framework.AuditedErasure Framework.NativeTheoryJudgment
open Polynomial GaloisRoots

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

inductive Query (L : Type v) where
  | trace
  | norm
  | orbit
  | fixed (expression : L → L)

abbrev Upstairs : Query L → Type v
  | .orbit => L[X]
  | .trace => L
  | .norm => L
  | .fixed _ => L

abbrev Downstairs : Query L → Type u
  | .orbit => K[X]
  | .trace => K
  | .norm => K
  | .fixed _ => K

def embed : (q : Query L) → Downstairs (K := K) q → Upstairs q
  | .trace => algebraMap K L
  | .norm => algebraMap K L
  | .orbit => Polynomial.map (algebraMap K L)
  | .fixed _ => algebraMap K L

def evaluate : (q : Query L) → L → Upstairs q
  | .trace => fun x => (∑ σ : L ≃ₐ[K] L, σ x : L)
  | .norm => fun x => (∏ σ : L ≃ₐ[K] L, σ x : L)
  | .orbit => GaloisRoots.orbitPolynomial (K := K)
  | .fixed expression => expression

def output : (q : Query L) → Downstairs (K := K) q → ProblemDefinitions.InvariantOutput K L
  | .trace => fun (value : K) => .trace value
  | .norm => fun (value : K) => .norm value
  | .orbit => fun (value : K[X]) => .orbit value
  | .fixed expression => fun (value : K) => .fixed expression value

/-- The expression, channel and actual base payload are all bound together. -/
def Returned (q : Query L) (α : L) (result : Upstairs q)
    (answer : ProblemDefinitions.RootUseAnswer K L) : Prop :=
  ∃ value : Downstairs (K := K) q,
    answer.root = α ∧ answer.output = output q value ∧ result = embed (K := K) q value

inductive OutputClaim where
  | outputInBase
  | rootInBase
  deriving DecidableEq

inductive OutputSource where
  | rootEquation
  | finiteGaloisLaw
  | selectedExpressionLaw
  deriving DecidableEq

def bridge (p : K[X]) (α : L) (q : Query L) :
    RepresentationContext (ProblemDefinitions.rootUseProblem (L := L) p) () := by
  classical
  exact {
    State := {x : L // aeval x p = 0}
    Old := K[X]
    New := L
    Structure := L
    Expression := Upstairs q
    Claim := OutputClaim
    Source := OutputSource
    oldView := fun _ => p
    newView := fun x => x.val
    expression := evaluate (K := K) q
    lowerRepresentable := fun U => U ∈ Set.range (algebraMap K L)
    returns := Returned q α
    available := fun claim => match claim with
      | .outputInBase => evaluate (K := K) q α ∈ Set.range (embed (K := K) q)
      | .rootInBase => False
    permitted := fun claim => claim ≠ .rootInBase
    claimed := fun _ _ claim => claim = .outputInBase
    declaredSources := fun _ => True
    usedSources := fun _ _ _ => True
    admissible := fun U => U = α
    gate := fun U answer => if Returned q α (evaluate (K := K) q U) answer ∧
      aeval answer.root p = 0 ∧ ProblemDefinitions.outputAudit answer.root answer.output then .pass else .fail }

def answer (q : Query L) (α : L) (value : Downstairs (K := K) q) :
    ProblemDefinitions.RootUseAnswer K L := ⟨α, output q value⟩

omit [IsGalois K L] in
theorem returned_answer (q : Query L) (α : L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α) :
    Returned q α (evaluate (K := K) q α) (answer q α value) :=
  ⟨value, rfl, rfl, equal.symm⟩

omit [IsGalois K L] in
theorem audit_passes (p : K[X]) (α : L) (q : Query L) (value : Downstairs (K := K) q)
    (root : aeval α p = 0) (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    (bridge p α q).AuditPasses α (answer q α value) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have returned := returned_answer q α value equal
    change (if Returned q α (evaluate (K := K) q α) (answer q α value) ∧
      aeval α p = 0 ∧ ProblemDefinitions.outputAudit α (output q value)
      then PaperGateStatus.pass else .fail) = .pass
    simp only [returned, root, audited, and_self, ↓reduceIte]
  · intro claim selected
    change claim = .outputInBase at selected
    subst claim
    exact ⟨value, equal⟩
  · intro _ _
    trivial
  · intro claim selected
    change claim = .outputInBase at selected
    subst claim
    exact OutputClaim.noConfusion

def certificate (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    RepresentationProofPackage (bridge p α q) α (answer q α value) where
  saturation := ProblemDefinitions.root_use_saturated p irreducible degree
  strictness := root_interface_strict (L := L) p α β different rootα rootβ
  nonDescent := root_not_base p irreducible degree α rootα
  auditedDescent := ⟨returned_answer q α value equal,
    (ProblemDefinitions.root_answer_accepted_iff p (answer q α value)).mpr
      ⟨rootα, audited, root_not_base p irreducible degree α rootα⟩,
    audit_passes p α q value rootα equal audited⟩
  resolution := (ProblemDefinitions.root_answer_accepted_iff p (answer q α value)).mpr
    ⟨rootα, audited, root_not_base p irreducible degree α rootα⟩
  audit := audit_passes p α q value rootα equal audited

/-- The orbit query uses distinct orbit elements, not automorphisms with repetitions. -/
theorem orbit_expression (α : L) : evaluate (K := K) .orbit α =
    (minpoly K α).map (algebraMap K L) := orbitPolynomial_eq_minpoly α

theorem trace_expression (α : L) : embed (.trace : Query L) (Algebra.trace K L α) =
    evaluate (K := K) .trace α := trace_eq_sum_automorphisms (K := K) α

theorem norm_expression (α : L) : embed (.norm : Query L) (Algebra.norm K α) =
    evaluate (K := K) .norm α := Algebra.norm_eq_prod_automorphisms K α

theorem canonical_output_exists (α : L) (q : Query L)
    (fixed : ∀ expression, q = .fixed expression →
      ∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) :
    ∃ value : Downstairs (K := K) q,
      embed (K := K) q value = evaluate (K := K) q α ∧ ProblemDefinitions.outputAudit α (output q value) := by
  cases q with
  | trace => exact ⟨Algebra.trace K L α, trace_expression (K := K) α, trace_expression (K := K) α⟩
  | norm => exact ⟨Algebra.norm K α, norm_expression (K := K) α, norm_expression (K := K) α⟩
  | orbit => exact ⟨minpoly K α, (orbit_expression α).symm, (orbit_expression α).symm⟩
  | fixed expression =>
    obtain ⟨value, equal, _⟩ := (fixed_scalar_unique (expression α)).mpr (fixed expression rfl)
    exact ⟨value, equal, equal, fixed expression rfl⟩

def signature : SignatureSyntax.Signature :=
  ⟨2, [.arrow (.atom (0 : Fin 2)) (.atom (1 : Fin 2))]⟩

def program : SignatureSyntax.Term signature []
    (.arrow (.atom (0 : Fin 2)) (.atom (1 : Fin 2))) :=
  .lambda (.apply (SignatureSyntax.Term.primitive (Sig := signature) (0 : Fin 1)) (.variable .here))

def symbolicProfile : SignatureSyntax.Profile signature :=
  ⟨ProfileSyntax.representationSkeleton, ⟨.atom (0 : Fin 2), .atom (1 : Fin 2), program⟩⟩

def descriptor : SignatureSyntax.ErasedProfile := ⟨signature, symbolicProfile⟩

def interpretation (q : Query L) : SignatureSyntax.Interpretation signature where
  carriers := ![L, Upstairs q]
  primitives := Fin.cases (evaluate (K := K) q) (fun i => Fin.elim0 i)

def syntaxRealization (p : K[X]) (α : L) (q : Query L) :
    SignatureSyntax.Realization (bridge p α q) symbolicProfile :=
  ⟨interpretation (K := K) q, Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

omit [IsGalois K L] in
theorem evaluates_every_input (p : K[X]) (α : L) (q : Query L) (U : L) :
    symbolicProfile.expression.program.eval (interpretation (K := K) q)
      (SignatureSyntax.Environment.empty _) U = (bridge p α q).expression U := rfl

def queryInstance (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) : RawInstance descriptor :=
  ⟨ProblemDefinitions.rootUseProblem p, (), bridge p α q, α, answer q α value,
    selectedTypingOfRealization (syntaxRealization p α q) α rfl,
    (certificate p irreducible degree α β rootα rootβ different q value equal audited).submission⟩

omit [IsGalois K L] in
theorem validated (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    (queryInstance p irreducible degree α β rootα rootβ different q value equal audited).Validated :=
  proof_package_submission_validated _ _ _
    (certificate p irreducible degree α β rootα rootβ different q value equal audited)

def realization (p : K[X]) (α : L) (q : Query L) : InterfaceRealization (bridge p α q) where
  transition := ⟨NativeGaloisCases.lowerPackage p, NativeGaloisCases.promotedPackage (L := L) p⟩
  lowerState := fun _ => (0 : K)
  promotedState := fun x => (x.val : L)
  lowerRead := Equiv.refl _
  promotedRead := Equiv.refl _
  lowerCommutes := fun _ => rfl
  promotedCommutes := fun _ => rfl

def scope (p : K[X]) (α : L) (q : Query L) (value : Downstairs (K := K) q) :=
  DeclaredInstrumentJudgment.certificateScope (bridge p α q) α (answer q α value)

def instrument (p : K[X]) (α : L) (q : Query L) (value : Downstairs (K := K) q) :
    DeclaredInstrumentJudgment.InstrumentFor (bridge p α q) :=
  { DeclaredInstrumentJudgment.canonicalInstrument (bridge p α q) α (answer q α value) with
    sourcePolicy := fun c =>
      (DeclaredInstrumentJudgment.canonicalInstrument (bridge p α q) α (answer q α value)).sourcePolicy c ∧
        NativeGaloisCases.sourceComparisonDeclaration (L := L) p }

omit [IsGalois K L] in
theorem instrument_ready (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    instrumentReady (queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
      (scope p α q value) (instrument p α q value) := by
  have original := registered_ready _ (validated p irreducible degree α β rootα rootβ different q value equal audited)
  have checks : ∀ c, (DeclaredInstrumentJudgment.canonicalInstrument (bridge p α q) α (answer q α value)).Checks
      α (scope p α q value) c → (instrument p α q value).Checks α (scope p α q value) c := by
    intro c checked
    exact ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1,
      ⟨checked.2.2.2.2.1, NativeGaloisCases.source_comparison_declared p⟩, checked.2.2.2.2.2⟩
  exact ⟨fun field => ⟨(original.1 field).1, checks _ (original.1 field).2⟩, checks _ original.2⟩

def states (p : K[X]) (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) :
    List {x : L // aeval x p = 0} := [⟨α, rootα⟩, ⟨β, rootβ⟩]

theorem native_useful (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed (K := K) q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    Claims (NativeTheoryJudgment.context
      (queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
      (realization p α q) (states p α β rootα rootβ) (instrument p α q value))
      (scope p α q value) (realization p α q).transition
      (NativeTheoryJudgment.nativeInstrument (realization p α q) (instrument p α q value))
      .useful PaperClaimStatus.accepted := by
  apply (native_useful_iff _ _ _ _ _).mpr
  refine ⟨validated p irreducible degree α β rootα rootβ different q value equal audited,
    instrument_ready p irreducible degree α β rootα rootβ different q value equal audited, ?_, ?_⟩
  · intro x _
    exact ⟨NativeGaloisCases.lower_package_audit p 0,
      NativeGaloisCases.promoted_package_audit p x.val x.property⟩
  · exact ⟨⟨α, rootα⟩, by simp [states], ⟨β, rootβ⟩, by simp [states], rfl, different⟩

theorem native_output_exists (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (fixed : ∀ expression, q = .fixed expression →
      ∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) :
    ∃ value : Downstairs (K := K) q,
      ∃ equal : embed q value = evaluate (K := K) q α,
      ∃ audited : ProblemDefinitions.outputAudit α (output q value),
        Claims (NativeTheoryJudgment.context
          (queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
          (realization p α q) (states p α β rootα rootβ) (instrument p α q value))
          (scope p α q value) (realization p α q).transition
          (NativeTheoryJudgment.nativeInstrument (realization p α q) (instrument p α q value))
          .useful PaperClaimStatus.accepted := by
  obtain ⟨value, equal, audited⟩ := canonical_output_exists α q fixed
  exact ⟨value, equal, audited, native_useful p irreducible degree α β rootα rootβ different q value equal audited⟩

omit [IsGalois K L] in
theorem original_lower_candidates_retained (p : K[X]) (α : L) (q : Query L) (a : K) :
    Claims (LowerInstrumentJudgment.context (bridge p α q) (NativeGaloisCases.lowerPackage p)
      (LowerInstrumentJudgment.canonicalInstrument (bridge p α q)) α)
      (LowerInstrumentJudgment.emptyScope (bridge p α q)) (NativeGaloisCases.lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (bridge p α q) (NativeGaloisCases.lowerPackage p)
        (LowerInstrumentJudgment.canonicalInstrument (bridge p α q)))
      (.candidate a) PaperClaimStatus.accepted ↔ p.eval a = 0 := by
  rw [LowerInstrumentJudgment.canonical_candidate_iff _ _ (Equiv.refl _)]
  exact ProblemDefinitions.root_defect_zero_iff p a

omit [IsGalois K L] in
theorem same_output_native_lower (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : Query L) (value : Downstairs (K := K) q)
    (equal : embed q value = evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (output q value)) :
    Claims (LowerInstrumentJudgment.context (bridge p α q) (NativeGaloisCases.lowerPackage p)
      (LowerInstrumentJudgment.canonicalInstrument (bridge p α q)) α)
      (LowerInstrumentJudgment.emptyScope (bridge p α q)) (NativeGaloisCases.lowerPackage p)
      (LowerInstrumentJudgment.nativeInstrument (bridge p α q) (NativeGaloisCases.lowerPackage p)
        (LowerInstrumentJudgment.canonicalInstrument (bridge p α q)))
      (.answer (answer q α value)) PaperClaimStatus.accepted :=
  LowerInstrumentJudgment.canonical_validated_native_lower
    (queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
    (validated p irreducible degree α β rootα rootβ different q value equal audited)
    (NativeGaloisCases.lowerPackage p) (Equiv.refl _)

omit [IsGalois K L] in
theorem orbit_not_returned_by_trace_pair (p : K[X]) (α : L) (result : L × L) (value : K[X]) :
    ¬ (ProfileTransferCases.invariantBridge p α).returns result ⟨α, .orbit value⟩ :=
  fun returned => returned.2

omit [IsGalois K L] in
theorem fixed_not_returned_by_trace_pair (p : K[X]) (α : L) (result : L × L)
    (expression : L → L) (value : K) :
    ¬ (ProfileTransferCases.invariantBridge p α).returns result ⟨α, .fixed expression value⟩ :=
  fun returned => returned.2

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The forgotten payload was invisible to the old projection even without its audit. -/
theorem fixed_projection_forgets_payload (α : L) (f g : L → L) (a b : K) :
    ProfileTransferCases.invariantRead ⟨α, .fixed f a⟩ =
      ProfileTransferCases.invariantRead ⟨α, .fixed g b⟩ := rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem trace_rejects_orbit_output (α : L) (result : L) (value : K[X]) :
    ¬ Returned (.trace : Query L) α result ⟨α, .orbit value⟩ := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

omit [FiniteDimensional K L] [IsGalois K L] in
theorem fixed_return_binds_function (α : L) (f g : L → L) (result : L) (value : K)
    (returned : Returned (.fixed f) α result ⟨α, .fixed g value⟩) : g = f := by
  obtain ⟨_, _, same, _⟩ := returned
  exact (ProblemDefinitions.InvariantOutput.fixed.inj same).1

omit [FiniteDimensional K L] [IsGalois K L] in
theorem wrong_fixed_function_rejected (α : L) (f g : L → L) (result : L) (value : K)
    (different : g ≠ f) : ¬ Returned (.fixed f) α result ⟨α, .fixed g value⟩ :=
  fun returned => different (fixed_return_binds_function α f g result value returned)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem wrong_expression_value_rejected (q : Query L) (α : L) (value : Downstairs (K := K) q)
    (result : Upstairs q) (different : result ≠ embed q value)
    (outputInjective : Function.Injective (output (K := K) q)) :
    ¬ Returned q α result (answer q α value) := by
  rintro ⟨other, _, sameOutput, equal⟩
  have sameValue : value = other := outputInjective sameOutput
  subst other
  exact different equal

omit [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] in
theorem output_injective (q : Query L) : Function.Injective (output (K := K) q) := by
  cases q <;> intro a b same <;> cases same <;> rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem forged_value_rejected (q : Query L) (α : L) (value : Downstairs (K := K) q)
    (result : Upstairs q) (different : result ≠ embed q value) :
    ¬ Returned q α result (answer q α value) :=
  wrong_expression_value_rejected q α value result different (output_injective q)

omit [IsGalois K L] in
theorem root_overread_blocked (p : K[X]) (α : L) (q : Query L) :
    ¬ (bridge p α q).available .rootInBase := id

theorem real_sqrt_two_orbit_native_case :
    ∃ equal : embed (.orbit : Query SqrtTwo.RealExtension) SqrtTwo.polynomial =
        evaluate (K := ℚ) .orbit SqrtTwo.realRoot,
      ∃ audited : ProblemDefinitions.outputAudit SqrtTwo.realRoot
          (output (.orbit : Query SqrtTwo.RealExtension) SqrtTwo.polynomial),
        Claims (NativeTheoryJudgment.context
          (queryInstance SqrtTwo.polynomial SqrtTwo.polynomial_irreducible NativeGaloisCases.realPolynomialDegree
            SqrtTwo.realRoot (-SqrtTwo.realRoot) NativeGaloisCases.realRootEquation
            NativeGaloisCases.realConjugateRootEquation NativeGaloisCases.realRootDistinct .orbit
            SqrtTwo.polynomial equal audited)
          (realization SqrtTwo.polynomial SqrtTwo.realRoot .orbit)
          (states SqrtTwo.polynomial SqrtTwo.realRoot (-SqrtTwo.realRoot)
            NativeGaloisCases.realRootEquation NativeGaloisCases.realConjugateRootEquation)
          (instrument SqrtTwo.polynomial SqrtTwo.realRoot .orbit SqrtTwo.polynomial))
          (scope SqrtTwo.polynomial SqrtTwo.realRoot .orbit SqrtTwo.polynomial)
          (realization SqrtTwo.polynomial SqrtTwo.realRoot .orbit).transition
          (NativeTheoryJudgment.nativeInstrument
            (realization SqrtTwo.polynomial SqrtTwo.realRoot .orbit)
            (instrument SqrtTwo.polynomial SqrtTwo.realRoot .orbit SqrtTwo.polynomial))
          .useful PaperClaimStatus.accepted := by
  have equal : embed (.orbit : Query SqrtTwo.RealExtension) SqrtTwo.polynomial =
      evaluate (K := ℚ) .orbit SqrtTwo.realRoot := by
    change SqrtTwo.polynomial.map (algebraMap ℚ SqrtTwo.RealExtension) =
      GaloisRoots.orbitPolynomial (K := ℚ) SqrtTwo.realRoot
    rw [orbitPolynomial_eq_minpoly, SqrtTwo.realRoot_minpoly]
  exact ⟨equal, equal, native_useful _ SqrtTwo.polynomial_irreducible
    NativeGaloisCases.realPolynomialDegree _ _ NativeGaloisCases.realRootEquation
    NativeGaloisCases.realConjugateRootEquation NativeGaloisCases.realRootDistinct .orbit
    SqrtTwo.polynomial equal equal⟩

omit [FiniteDimensional K L] [IsGalois K L] in
theorem same_point_wrong_function_control (α : L) :
    (fun _ : L => (0 : L)) α = (fun x : L => x - α) α ∧
    ¬ Returned (.fixed (fun _ : L => 0)) α 0
      (⟨α, .fixed (fun x : L => x - α) (0 : K)⟩ : ProblemDefinitions.RootUseAnswer K L) := by
  refine ⟨by simp, wrong_fixed_function_rejected α _ _ 0 0 ?_⟩
  intro same
  have impossible := congrFun same (α + 1)
  simp at impossible

omit [IsGalois K L] in
theorem wrong_function_blocks_certificate (p : K[X]) (α : L) (f g : L → L) (value : K)
    (different : g ≠ f) :
    ¬ RepresentationSAU (bridge p α (.fixed f)) α ⟨α, .fixed g value⟩ := by
  rintro ⟨W⟩
  exact wrong_fixed_function_rejected α f g _ value different W.auditedDescent.1

omit [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] in
theorem empty_ledger_blocks (C : RawInstance descriptor) (R : InterfaceRealization C.bridge)
    (Γ : DeclaredInstrumentJudgment.Scope C.bridge) (I : DeclaredInstrumentJudgment.InstrumentFor C.bridge) :
    ¬ Claims (NativeTheoryJudgment.context C R [] I) Γ R.transition
      (NativeTheoryJudgment.nativeInstrument R I) .useful PaperClaimStatus.accepted :=
  NativeTheoryJudgment.empty_comparison_ledger_blocks C R Γ I

omit [FiniteDimensional K L] [IsGalois K L] in
theorem embed_injective (q : Query L) : Function.Injective (embed (K := K) q) := by
  cases q with
  | trace => exact (algebraMap K L).injective
  | norm => exact (algebraMap K L).injective
  | orbit => exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  | fixed _ => exact (algebraMap K L).injective

theorem unique_base_value (α : L) (q : Query L)
    (fixed : ∀ expression, q = .fixed expression →
      ∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) :
    ∃! value : Downstairs (K := K) q, embed (K := K) q value = evaluate (K := K) q α := by
  obtain ⟨value, equal, _⟩ := canonical_output_exists α q fixed
  exact ⟨value, equal, fun other otherEqual => (embed_injective q) (otherEqual.trans equal.symm)⟩

end SixBirdsSAU.Domain.NativeGaloisOutputCases
end
