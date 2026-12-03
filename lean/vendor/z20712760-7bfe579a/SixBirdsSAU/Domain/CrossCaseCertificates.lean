import SixBirdsSAU.Framework.CaseProjection
import SixBirdsSAU.Domain.ImaginaryDefinitions
import SixBirdsSAU.Domain.JetDefinitions
import SixBirdsSAU.Domain.ProblemDefinitions
import SixBirdsSAU.Domain.GaloisSymmetric
import SixBirdsSAU.Domain.GaloisSqrtTwo
import SixBirdsSAU.Domain.GraphTriangle

noncomputable section
namespace SixBirdsSAU.Domain.CrossCaseCertificates
open Framework Polynomial

/-- Actual complex conjugation restricted to the four literal phases. -/
def phaseConjugation (z : ImaginaryDefinitions.Phase) : ImaginaryDefinitions.Phase :=
  ⟨star z.val, by rcases z.property with h | h | h | h <;> rw [h] <;> norm_num⟩

theorem phase_conjugation_norm_audit (z : ImaginaryDefinitions.Phase) :
    ImaginaryDefinitions.shadow (phaseConjugation z) = ImaginaryDefinitions.shadow z ∧
    Complex.normSq z.val = 1 ∧ z.val * (phaseConjugation z).val = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    rfl
  · rcases z.property with h | h | h | h <;> rw [h] <;> norm_num [Complex.normSq_apply]
  · change z.val * star z.val = 1
    rcases z.property with h | h | h | h <;> rw [h] <;> norm_num

theorem imaginary_six_fields :
    ValSAU ImaginaryDefinitions.literalCertificate ∧
    (∀ H : ImaginaryDefinitions.RealShadow → ImaginaryDefinitions.RealShadow,
      ImaginaryDefinitions.halfStepDefect H = 1) ∧
    Strict ImaginaryDefinitions.shadow (id : ImaginaryDefinitions.Phase → ImaginaryDefinitions.Phase) ∧
    ImaginaryDefinitions.literalContext.NonDesc ImaginaryDefinitions.quarterTurn ∧
    ImaginaryDefinitions.literalContext.AuditedReturn ImaginaryDefinitions.quarterTurn
      ImaginaryDefinitions.rootAnswer ∧
    SAU ImaginaryDefinitions.literalContext ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer ∧
    (∀ z : ImaginaryDefinitions.Phase,
      ImaginaryDefinitions.shadow (phaseConjugation z) = ImaginaryDefinitions.shadow z ∧
      Complex.normSq z.val = 1 ∧ z.val * (phaseConjugation z).val = 1) ∧
    ¬ ImaginaryDefinitions.literalContext.claimed ImaginaryDefinitions.quarterTurn
      ImaginaryDefinitions.rootAnswer .quarterDescends := by
  exact ⟨ImaginaryDefinitions.literalCertificate.validated,
    ImaginaryDefinitions.halfStepDefect_one, ImaginaryDefinitions.literal_strictness,
    ImaginaryDefinitions.literalCertificate.nonDescent,
    ImaginaryDefinitions.literalCertificate.auditedDescent, ⟨ImaginaryDefinitions.literalCertificate⟩,
    phase_conjugation_norm_audit, ImaginaryDefinitions.false_quarter_claim_blocked.2.2⟩

theorem quotient_epsilon_not_scalar :
    PolynomialJets.RealDefinitions.epsilon ∉
      Set.range (algebraMap ℝ PolynomialJets.RealDefinitions.DualQuotient) := by
  rintro ⟨r, same⟩
  apply PolynomialJets.epsilon_not_scalar (R := ℝ)
  refine ⟨r, ?_⟩
  have image := congrArg PolynomialJets.RealDefinitions.quotientEquiv same
  simpa only [AlgEquiv.commutes, PolynomialJets.RealDefinitions.quotientEquiv_epsilon] using image

theorem calculus_six_fields (x : ℝ) :
    ProfileSaturated (PolynomialJets.jetProfile x) () ∧
    Strict (fun p : ℝ[X] => p.eval x) (PolynomialJets.jet x) ∧
    PolynomialJets.RealDefinitions.epsilon ∉
      Set.range (algebraMap ℝ PolynomialJets.RealDefinitions.DualQuotient) ∧
    PolynomialJets.RealDefinitions.epsilon ^ 2 = 0 ∧
    PolynomialJets.RealDefinitions.epsilon ≠ 0 ∧
    PolynomialJets.RealDefinitions.quotientEquiv PolynomialJets.RealDefinitions.epsilon = DualNumber.eps ∧
    (∀ r : ℝ, r ^ 2 = 0 → r = 0) ∧
    (∀ p : ℝ[X],
      PolynomialJets.RealDefinitions.dualNumberAlgebra.standardPart
        (PolynomialJets.RealDefinitions.dualNumberAlgebra.firstJet x p) = p.eval x ∧
      PolynomialJets.RealDefinitions.dualNumberAlgebra.coefficient
        (PolynomialJets.RealDefinitions.dualNumberAlgebra.firstJet x p) = deriv (fun t => p.eval t) x) ∧
    ProfileAcceptedAnswer (PolynomialJets.jetProfile x) () (PolynomialJets.derivativeAnswer x) ∧
    RepresentationSAU (PolynomialJets.jetBridge x) DualNumber.eps
      (PolynomialJets.derivativeAnswer x) ∧
    (PolynomialJets.jetBridge x).AuditPasses DualNumber.eps
      (PolynomialJets.derivativeAnswer x) ∧
    ¬ (PolynomialJets.jetBridge x).claimed DualNumber.eps
      (PolynomialJets.derivativeAnswer x) .epsilonIsScalar := by
  exact ⟨(PolynomialJets.jetCertificate x).saturation, (PolynomialJets.jetCertificate x).strictness,
    quotient_epsilon_not_scalar, PolynomialJets.RealDefinitions.epsilon_square_zero,
    PolynomialJets.RealDefinitions.epsilon_ne_zero, PolynomialJets.RealDefinitions.quotientEquiv_epsilon,
    fun r zero => (sq_eq_zero_iff).mp zero,
    fun p => ⟨PolynomialJets.RealDefinitions.quotient_first_jet_value x p,
      PolynomialJets.RealDefinitions.quotient_first_jet_derivative x p⟩,
    (PolynomialJets.jetCertificate x).resolution, PolynomialJets.jet_sau x,
    PolynomialJets.jet_audit_passes x, (by decide : PolynomialJets.JetClaim.epsilonIsScalar ≠ .coefficientRecoversDerivative)⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The actual complete-root coefficient and symmetric-expression audit. -/
def fullSymmetricAudit (p : K[X]) : Prop :=
  ∃ roots : Finset L, roots.card = p.natDegree ∧
    (∀ α : L, α ∈ roots ↔ aeval α p = 0) ∧
    (∀ j : ℕ, j ≤ roots.card →
      MvPolynomial.aeval (fun α : roots => (α : L)) (MvPolynomial.esymm roots K j) =
        algebraMap K L ((-1 : K) ^ j * p.coeff (roots.card - j))) ∧
    (∀ expression : MvPolynomial roots K, expression.IsSymmetric →
      MvPolynomial.aeval (fun α : roots => (α : L)) expression ∈ Set.range (algebraMap K L))

theorem galois_six_fields (p : K[X]) (irreducible : Irreducible p) (monic : p.Monic)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ α β : L, α ≠ β ∧ aeval α p = 0 ∧ aeval β p = 0 ∧
      ProfileSaturated (GaloisRoots.ProblemDefinitions.rootUseProblem (L := L) p) () ∧
      Strict (fun _ : {x : L // aeval x p = 0} => p) (fun x => x.val) ∧
      α ∉ Set.range (algebraMap K L) ∧
      fullSymmetricAudit (L := L) p ∧
      IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ ∧
      (∀ x : L, (∃! value : K, algebraMap K L value = x) ↔
        ∀ σ : L ≃ₐ[K] L, σ x = x) ∧
      (algebraMap K L (Algebra.trace K L α) = ∑ σ : L ≃ₐ[K] L, σ α) ∧
      (algebraMap K L (Algebra.norm K α) = ∏ σ : L ≃ₐ[K] L, σ α) ∧
      RepresentationSAU (GaloisRoots.invariantBridge p α) α (GaloisRoots.invariantReturn (K := K) α) ∧
      (GaloisRoots.invariantBridge p α).AuditPasses α (GaloisRoots.invariantReturn (K := K) α) ∧
      ProfileAcceptedAnswer (GaloisRoots.ProblemDefinitions.rootUseProblem p) ()
        (GaloisRoots.ProblemDefinitions.traceAnswer (K := K) α) ∧
      ProfileAcceptedAnswer (GaloisRoots.ProblemDefinitions.rootUseProblem p) ()
        (GaloisRoots.ProblemDefinitions.normAnswer (K := K) α) ∧
      ProfileAcceptedAnswer (GaloisRoots.ProblemDefinitions.rootUseProblem p) ()
        (⟨α, .orbit p⟩ : GaloisRoots.ProblemDefinitions.RootUseAnswer K L) ∧
      ¬ (GaloisRoots.invariantBridge p α).claimed α (GaloisRoots.invariantReturn (K := K) α) .rootInBase := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := GaloisRoots.splitting_root_pair p separable degree splits
  refine ⟨α, β, different, rootα, rootβ,
    GaloisRoots.ProblemDefinitions.root_use_saturated p irreducible degree,
    GaloisRoots.root_interface_strict p α β different rootα rootβ,
    GaloisRoots.root_not_base p irreducible degree α rootα,
    GaloisRoots.symmetric_descent_from_splitting p monic separable splits,
    IsGalois.fixedField_top, GaloisRoots.fixed_scalar_unique,
    trace_eq_sum_automorphisms (K := K) α, Algebra.norm_eq_prod_automorphisms K α,
    ⟨GaloisRoots.invariantCertificate p irreducible degree α β rootα rootβ different⟩,
    GaloisRoots.invariant_audit_passes p α rootα,
    GaloisRoots.ProblemDefinitions.trace_answer_accepted p irreducible degree α rootα,
    GaloisRoots.ProblemDefinitions.norm_answer_accepted p irreducible degree α rootα,
    GaloisRoots.ProblemDefinitions.source_orbit_answer_accepted p irreducible monic degree α rootα, ?_⟩
  change ¬ (GaloisRoots.InvariantClaim.rootInBase = .traceInBase ∨
    GaloisRoots.InvariantClaim.rootInBase = .normInBase)
  decide

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

/-- The four source slots have fixed mathematical certificate types. Each
variable root or cycle is tied to its actual equation, datum and returned answer. -/
structure CanonicalWitnessVector (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) where
  imaginaryCertificate : ProofPackage ImaginaryDefinitions.literalContext
    ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer
  calculusCertificate : RepresentationProofPackage (PolynomialJets.jetBridge x)
    DualNumber.eps (PolynomialJets.derivativeAnswer x)
  root : L
  secondRoot : L
  rootEquation : aeval root p = 0
  secondRootEquation : aeval secondRoot p = 0
  distinctRoots : root ≠ secondRoot
  galoisCertificate : RepresentationProofPackage (GaloisRoots.invariantBridge p root)
    root (GaloisRoots.invariantReturn (K := K) root)
  cycle : GraphCohomology.Cycle G k
  nonzeroPeriod : GraphCohomology.period cycle a ≠ 0
  cohomologyCertificate : RepresentationProofPackage (GraphCohomology.obstructionBridge G a)
    a (.inr cycle)

theorem canonical_vector_exists (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits)
    (obstructed : GraphCohomology.classOf (k := k) G a ≠ 0) :
    Nonempty (CanonicalWitnessVector (L := L) p x G a) := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := GaloisRoots.splitting_root_pair p separable degree splits
  obtain ⟨γ, periodNonzero⟩ := GraphCohomology.nonzero_class_has_period G a obstructed
  exact ⟨{
    imaginaryCertificate := ImaginaryDefinitions.literalCertificate
    calculusCertificate := PolynomialJets.jetCertificate x
    root := α
    secondRoot := β
    rootEquation := rootα
    secondRootEquation := rootβ
    distinctRoots := different
    galoisCertificate := GaloisRoots.invariantCertificate p irreducible degree α β rootα rootβ different
    cycle := γ
    nonzeroPeriod := periodNonzero
    cohomologyCertificate := GraphCohomology.obstructionCertificate G a γ periodNonzero }⟩

def canonicalWitnessVector (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits)
    (obstructed : GraphCohomology.classOf (k := k) G a ≠ 0) :
    CanonicalWitnessVector (L := L) p x G a :=
  Classical.choice (canonical_vector_exists p x G a irreducible separable degree splits obstructed)

/-- All four projections keep their original operations and returned answers. -/
def canonicalSixFieldProjections {p : K[X]} {x : ℝ} {G : GraphCohomology.Graph V E}
    {a : GraphCohomology.Cochain E k} (W : CanonicalWitnessVector (L := L) p x G a) :
    SixFieldProjection (updateRepresentation ImaginaryDefinitions.literalContext)
      ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer ×
    SixFieldProjection (PolynomialJets.jetBridge x) DualNumber.eps
      (PolynomialJets.derivativeAnswer x) ×
    SixFieldProjection (GaloisRoots.invariantBridge p W.root) W.root
      (GaloisRoots.invariantReturn (K := K) W.root) ×
    SixFieldProjection (GraphCohomology.obstructionBridge G a) a (.inr W.cycle) :=
  (sixFieldProjection (updateRepresentationCertificate W.imaginaryCertificate),
    sixFieldProjection W.calculusCertificate, sixFieldProjection W.galoisCertificate,
    sixFieldProjection W.cohomologyCertificate)

omit [IsGalois K L] in
/-- An exact graph instance cannot enter the canonical saturated vector even if
its other three case slots are populated. -/
theorem exact_graph_cannot_supply_vector (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (φ : GraphCohomology.Potential V k) :
    ¬ Nonempty (CanonicalWitnessVector (L := L) p x G (GraphCohomology.coboundary G φ)) := by
  rintro ⟨W⟩
  exact W.nonzeroPeriod (GraphCohomology.exact_zero_periods G φ W.cycle)

/-- The source uniform normal form follows from constructed cases. Every
non-descent and audited return names the same promoted structure and answer. -/
theorem four_case_normal_form (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits)
    (obstructed : GraphCohomology.classOf (k := k) G a ≠ 0) :
    ∃ (α : L) (γ : GraphCohomology.Cycle G k),
      (ImaginaryDefinitions.literalContext.NonDesc ImaginaryDefinitions.quarterTurn ∧
        ImaginaryDefinitions.literalContext.AuditedReturn ImaginaryDefinitions.quarterTurn
          ImaginaryDefinitions.rootAnswer) ∧
      ((DualNumber.eps : DualNumber ℝ) ∉ Set.range (algebraMap ℝ (DualNumber ℝ)) ∧
        (PolynomialJets.jetBridge x).AuditedReturn DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
        ∀ f : ℝ[X], (PolynomialJets.jetBridge x).expression DualNumber.eps f =
          deriv (fun t => f.eval t) x) ∧
      (α ∉ Set.range (algebraMap K L) ∧
        (GaloisRoots.invariantBridge p α).AuditedReturn α (GaloisRoots.invariantReturn (K := K) α) ∧
        ∀ expression : L → L, (∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) →
          ∃! value : K, algebraMap K L value = expression α) ∧
      ((¬ ∃ φ, GraphCohomology.coboundary (k := k) G φ = a) ∧
        (GraphCohomology.obstructionBridge G a).AuditedReturn a (.inr γ) ∧
        (GraphCohomology.classOf (k := k) G a = 0 ↔
          ∃ φ, GraphCohomology.coboundary (k := k) G φ = a)) := by
  let W := canonicalWitnessVector (L := L) p x G a irreducible separable degree splits obstructed
  refine ⟨W.root, W.cycle,
    ⟨W.imaginaryCertificate.nonDescent, W.imaginaryCertificate.auditedDescent⟩,
    ⟨W.calculusCertificate.nonDescent, W.calculusCertificate.auditedDescent, ?_⟩,
    ⟨W.galoisCertificate.nonDescent, W.galoisCertificate.auditedDescent, ?_⟩,
    W.cohomologyCertificate.nonDescent, W.cohomologyCertificate.auditedDescent,
    GraphCohomology.class_zero_iff_exact G a⟩
  · intro f
    have coefficient := congrFun W.calculusCertificate.auditedDescent.1 f
    exact coefficient.trans f.deriv.symm
  · intro expression fixed
    exact (GaloisRoots.fixed_scalar_unique (expression W.root)).mpr fixed

/-- A concrete populated vector uses the actual positive real root in
Q(sqrt(2)), its negative, and the actual rational triangle obstruction. -/
theorem concrete_vector_exists (x : ℝ) :
    ∃ W : CanonicalWitnessVector (L := GaloisRoots.SqrtTwo.RealExtension)
      GaloisRoots.SqrtTwo.polynomial x GraphCohomology.triangle
      (GraphCohomology.triangleWitness (k := ℚ)),
      W.root = GaloisRoots.SqrtTwo.realRoot ∧
      W.secondRoot = -GaloisRoots.SqrtTwo.realRoot ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).trace = 0 ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).norm = -2 := by
  have rootEquation : aeval GaloisRoots.SqrtTwo.realRoot GaloisRoots.SqrtTwo.polynomial = 0 := by
    rw [← GaloisRoots.SqrtTwo.realRoot_minpoly]
    exact minpoly.aeval ℚ GaloisRoots.SqrtTwo.realRoot
  have secondEquation : aeval (-GaloisRoots.SqrtTwo.realRoot) GaloisRoots.SqrtTwo.polynomial = 0 := by
    simpa [GaloisRoots.SqrtTwo.polynomial] using rootEquation
  have different : GaloisRoots.SqrtTwo.realRoot ≠ -GaloisRoots.SqrtTwo.realRoot := by
    intro equal
    apply GaloisRoots.SqrtTwo.root_ne_neg
    apply GaloisRoots.SqrtTwo.realEquiv.injective
    simpa only [map_neg, GaloisRoots.SqrtTwo.realEquiv_root] using equal
  have degree : 1 < GaloisRoots.SqrtTwo.polynomial.natDegree := by
    norm_num [GaloisRoots.SqrtTwo.polynomial]
  obtain ⟨γ, periodNonzero⟩ := GraphCohomology.nonzero_class_has_period GraphCohomology.triangle
    (GraphCohomology.triangleWitness (k := ℚ)) (GraphCohomology.triangle_h1 (k := ℚ)).2
  let W : CanonicalWitnessVector (L := GaloisRoots.SqrtTwo.RealExtension)
      GaloisRoots.SqrtTwo.polynomial x GraphCohomology.triangle
      (GraphCohomology.triangleWitness (k := ℚ)) := {
    imaginaryCertificate := ImaginaryDefinitions.literalCertificate
    calculusCertificate := PolynomialJets.jetCertificate x
    root := GaloisRoots.SqrtTwo.realRoot
    secondRoot := -GaloisRoots.SqrtTwo.realRoot
    rootEquation := rootEquation
    secondRootEquation := secondEquation
    distinctRoots := different
    galoisCertificate := GaloisRoots.invariantCertificate GaloisRoots.SqrtTwo.polynomial
      GaloisRoots.SqrtTwo.polynomial_irreducible degree GaloisRoots.SqrtTwo.realRoot
      (-GaloisRoots.SqrtTwo.realRoot) rootEquation secondEquation different
    cycle := γ
    nonzeroPeriod := periodNonzero
    cohomologyCertificate := GraphCohomology.obstructionCertificate GraphCohomology.triangle
      (GraphCohomology.triangleWitness (k := ℚ)) γ periodNonzero }
  exact ⟨W, rfl, rfl, GaloisRoots.SqrtTwo.realRoot_trace, GaloisRoots.SqrtTwo.realRoot_norm⟩

end SixBirdsSAU.Domain.CrossCaseCertificates
end
