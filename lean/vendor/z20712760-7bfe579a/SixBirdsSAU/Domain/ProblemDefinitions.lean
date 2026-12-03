import SixBirdsSAU.Domain.GaloisCertificate
import SixBirdsSAU.Domain.GaloisDescent
import SixBirdsSAU.Domain.GraphCertificate

noncomputable section

namespace SixBirdsSAU.Domain.GaloisRoots.ProblemDefinitions
open Polynomial Framework

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- All returned values have actual base-field types; an expression is source data,
not a claim that its value is automatically invariant. -/
inductive InvariantOutput (K : Type u) [Field K] (L : Type v) where
  | trace (value : K)
  | norm (value : K)
  | orbit (value : K[X])
  | fixed (expression : L → L) (value : K)

structure RootUseAnswer (K : Type u) [Field K] (L : Type v) where
  root : L
  output : InvariantOutput K L

def outputAudit (α : L) : InvariantOutput K L → Prop
  | .trace value => algebraMap K L value = ∑ σ : L ≃ₐ[K] L, σ α
  | .norm value => algebraMap K L value = ∏ σ : L ≃ₐ[K] L, σ α
  | .orbit value => value.map (algebraMap K L) = orbitPolynomial (K := K) α
  | .fixed expression value =>
    algebraMap K L value = expression α ∧
      ∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α

def rootDefect (p : K[X]) (a : K) : ℕ := by
  classical
  exact if p.eval a = 0 then 0 else 1

def invariantDefect (p : K[X]) (a : RootUseAnswer K L) : ℕ := by
  classical
  exact if aeval a.root p = 0 ∧ outputAudit a.root a.output then 0 else 1

/-- The source root-use problem, with exact numerical defect and four actual
invariant answer channels. Lower candidates remain individual base scalars. -/
def rootUseProblem (p : K[X]) : LowerProblemProfile where
  LowerTheory := K
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => K
  Answer := fun _ => RootUseAnswer K L
  Defect := fun _ => ℕ
  lowerDefect := fun _ => rootDefect p
  answerDefect := fun _ => invariantDefect p
  lowerEvaluation := fun _ d => d = 0
  visibleOrBridged := fun _ a => outputAudit a.root a.output
  sourcePolicy := fun _ a => aeval a.root p = 0
  auditPolicy := fun _ a => outputAudit a.root a.output
  lowerNonclaims := fun _ a => a.root ∉ Set.range (algebraMap K L)

theorem root_defect_zero_iff (p : K[X]) (a : K) :
    rootDefect p a = 0 ↔ p.eval a = 0 := by
  classical
  simp [rootDefect]

theorem root_defect_one (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (a : K) : rootDefect p a = 1 := by
  have noRoot : p.eval a ≠ 0 := fun h => no_base_root p irreducible degree ⟨a, h⟩
  simp [rootDefect, noRoot]

omit [IsGalois K L] in
theorem root_use_saturated (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) : ProfileSaturated (rootUseProblem (L := L) p) () := by
  intro a passing
  change rootDefect p a = 0 at passing
  rw [root_defect_one p irreducible degree a] at passing
  cases passing

omit [IsGalois K L] in
theorem invariant_defect_zero_iff (p : K[X]) (a : RootUseAnswer K L) :
    invariantDefect p a = 0 ↔ aeval a.root p = 0 ∧ outputAudit a.root a.output := by
  classical
  simp [invariantDefect]

omit [IsGalois K L] in
theorem root_answer_accepted_iff (p : K[X]) (a : RootUseAnswer K L) :
    ProfileAcceptedAnswer (rootUseProblem p) () a ↔
      aeval a.root p = 0 ∧ outputAudit a.root a.output ∧
        a.root ∉ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨audit, pass, root, _, nonbase⟩
    exact ⟨root, audit, nonbase⟩
  · rintro ⟨root, audit, nonbase⟩
    exact ⟨audit, (invariant_defect_zero_iff p a).mpr ⟨root, audit⟩,
      root, audit, nonbase⟩

def traceAnswer (α : L) : RootUseAnswer K L := ⟨α, .trace (Algebra.trace K L α)⟩
def normAnswer (α : L) : RootUseAnswer K L := ⟨α, .norm (Algebra.norm K α)⟩
def orbitAnswer (α : L) : RootUseAnswer K L := ⟨α, .orbit (minpoly K α)⟩

theorem trace_answer_accepted (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    ProfileAcceptedAnswer (rootUseProblem p) () (traceAnswer (K := K) α) :=
  (root_answer_accepted_iff p _).mpr
    ⟨root, trace_eq_sum_automorphisms (K := K) α,
      root_not_base p irreducible degree α root⟩

theorem norm_answer_accepted (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    ProfileAcceptedAnswer (rootUseProblem p) () (normAnswer (K := K) α) :=
  (root_answer_accepted_iff p _).mpr
    ⟨root, Algebra.norm_eq_prod_automorphisms K α,
      root_not_base p irreducible degree α root⟩

theorem orbit_answer_accepted (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    ProfileAcceptedAnswer (rootUseProblem p) () (orbitAnswer (K := K) α) :=
  (root_answer_accepted_iff p _).mpr
    ⟨root, (orbitPolynomial_eq_minpoly α).symm,
      root_not_base p irreducible degree α root⟩

theorem fixed_answer_exists_unique (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0)
    (expression : L → L) (fixed : ∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) :
    ∃! value : K, ProfileAcceptedAnswer (rootUseProblem p) ()
      (⟨α, .fixed expression value⟩ : RootUseAnswer K L) := by
  obtain ⟨value, equal, unique⟩ := (fixed_scalar_unique (expression α)).mpr fixed
  refine ⟨value, ?_, ?_⟩
  · exact (root_answer_accepted_iff p _).mpr
      ⟨root, ⟨equal, fixed⟩, root_not_base p irreducible degree α root⟩
  · intro other accepted
    have audited := (root_answer_accepted_iff p _).mp accepted
    exact unique other audited.2.1.1

omit [IsGalois K L] in
/-- The literal numerical candidate test agrees with the existing constructed
certificate's logical root test, without identifying candidates and answers. -/
theorem root_test_matches_certificate (p : K[X]) (a : K) :
    rootDefect p a = 0 ↔
      (invariantProfile (L := L) p).lowerEvaluation ()
        ((invariantProfile (L := L) p).lowerDefect () a) := root_defect_zero_iff p a

theorem splitting_supplies_accepted_answer (p : K[X]) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ a, ProfileAcceptedAnswer (rootUseProblem (L := L) p) () a := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := splitting_root_pair p separable degree splits
  exact ⟨traceAnswer (K := K) α, trace_answer_accepted p irreducible degree α rootα⟩

omit [IsGalois K L] in
/-- A purported identity-expression return would represent the forbidden root
itself downstairs, so it cannot pass the actual audit. -/
theorem identity_output_rejected (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) (value : K) :
    ¬ ProfileAcceptedAnswer (rootUseProblem p) ()
      (⟨α, .fixed id value⟩ : RootUseAnswer K L) := by
  intro accepted
  have audit := (root_answer_accepted_iff p _).mp accepted
  exact root_not_base p irreducible degree α root ⟨value, audit.2.1.1⟩

/-- The original same-root trace/norm certificate and the literal numerical
answer profile have exactly the same accepted payload, channel by channel. -/
theorem existing_return_accepted_iff (p : K[X]) (a : InvariantReturn K L) :
    ProfileAcceptedAnswer (invariantProfile p) () a ↔
      ProfileAcceptedAnswer (rootUseProblem p) () (⟨a.root, .trace a.trace⟩ : RootUseAnswer K L) ∧
      ProfileAcceptedAnswer (rootUseProblem p) () (⟨a.root, .norm a.norm⟩ : RootUseAnswer K L) := by
  constructor
  · rintro ⟨_, _, root, ⟨traceAudit, normAudit⟩, nonbase⟩
    exact ⟨(root_answer_accepted_iff p _).mpr ⟨root, traceAudit, nonbase⟩,
      (root_answer_accepted_iff p _).mpr ⟨root, normAudit, nonbase⟩⟩
  · rintro ⟨traceAccepted, normAccepted⟩
    obtain ⟨root, traceAudit, nonbase⟩ := (root_answer_accepted_iff p _).mp traceAccepted
    have normAudit := ((root_answer_accepted_iff p _).mp normAccepted).2.1
    have traceValue : a.trace = Algebra.trace K L a.root :=
      (algebraMap K L).injective (traceAudit.trans (trace_eq_sum_automorphisms (K := K) a.root).symm)
    have normValue : a.norm = Algebra.norm K a.root :=
      (algebraMap K L).injective (normAudit.trans (Algebra.norm_eq_prod_automorphisms K a.root).symm)
    exact ⟨⟨traceValue, normValue⟩, ⟨root, traceAudit, normAudit⟩,
      root, ⟨traceAudit, normAudit⟩, nonbase⟩

/-- Both literal returned scalars belong to the same root and answer as the
constructed six-field representation certificate. -/
theorem splitting_certificate_returns_literal_answers (p : K[X]) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ (α : L) (a : InvariantReturn K L),
      RepresentationSAU (invariantBridge p α) α a ∧
      ProfileAcceptedAnswer (rootUseProblem p) () (⟨a.root, .trace a.trace⟩ : RootUseAnswer K L) ∧
      ProfileAcceptedAnswer (rootUseProblem p) () (⟨a.root, .norm a.norm⟩ : RootUseAnswer K L) := by
  obtain ⟨α, a, ⟨certificate⟩⟩ := galois_invariant_sau p irreducible separable degree splits
  exact ⟨α, a, ⟨certificate⟩, (existing_return_accepted_iff p a).mp certificate.resolution⟩

theorem source_orbit_answer_accepted (p : K[X]) (irreducible : Irreducible p)
    (monic : p.Monic) (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    ProfileAcceptedAnswer (rootUseProblem p) () (⟨α, .orbit p⟩ : RootUseAnswer K L) := by
  apply (root_answer_accepted_iff p _).mpr
  refine ⟨root, ?_, root_not_base p irreducible degree α root⟩
  exact ((orbit_polynomials_descend α).2 p irreducible monic root).symm

theorem forged_trace_rejected (p : K[X]) (α : L) (value : K)
    (wrong : value ≠ Algebra.trace K L α) :
    ¬ ProfileAcceptedAnswer (rootUseProblem p) () (⟨α, .trace value⟩ : RootUseAnswer K L) := by
  intro accepted
  have audit := ((root_answer_accepted_iff p _).mp accepted).2.1
  exact wrong ((algebraMap K L).injective
    (audit.trans (trace_eq_sum_automorphisms (K := K) α).symm))

end SixBirdsSAU.Domain.GaloisRoots.ProblemDefinitions

namespace SixBirdsSAU.Domain.GraphCohomology.ProblemDefinitions
open Framework
variable {k : Type w} [Field k] {V : Type u} {E : Type v}

def potentialDefect (G : Graph V E) (a : Cochain E k) (φ : Potential V k) : ℕ := by
  classical
  exact if coboundary G φ = a then 0 else 1

/-- Positive answers carry a potential; negative answers carry a closed chain.
The class and period tests are actual predicates on the fixed graph and datum. -/
def descentAnswerAudit (G : Graph V E) (a : Cochain E k) : DescentAnswer G k → Prop
  | .inl φ => coboundary G φ = a ∧ classOf (k := k) G a = 0
  | .inr γ => period γ a ≠ 0 ∧ classOf (k := k) G a ≠ 0

def descentAnswerDefect (G : Graph V E) (a : Cochain E k) (answer : DescentAnswer G k) : ℕ := by
  classical
  exact if descentAnswerAudit G a answer then 0 else 1

/-- The source descent-use problem with all actual potentials as candidates,
both promoted answer polarities, and the explicit universal-overread exclusion. -/
def descentUseProblem (G : Graph V E) : LowerProblemProfile where
  LowerTheory := Potential V k
  Instrument := Unit
  Problem := Cochain E k
  Candidate := fun _ => Potential V k
  Answer := fun _ => DescentAnswer G k
  Defect := fun _ => ℕ
  lowerDefect := potentialDefect G
  answerDefect := descentAnswerDefect G
  lowerEvaluation := fun _ d => d = 0
  visibleOrBridged := descentAnswerAudit G
  sourcePolicy := answerPasses G
  auditPolicy := descentAnswerAudit G
  lowerNonclaims := fun a answer =>
    answerScope G a answer ∧ ¬ scopedClaim answer .allLocalDataExact

theorem potential_defect_zero_iff (G : Graph V E) (a : Cochain E k) (φ : Potential V k) :
    potentialDefect G a φ = 0 ↔ coboundary G φ = a := by
  classical
  simp [potentialDefect]

theorem descent_audit_iff_passes (G : Graph V E) (a : Cochain E k) (answer : DescentAnswer G k) :
    descentAnswerAudit G a answer ↔ answerPasses G a answer := by
  cases answer with
  | inl φ =>
    change (_ ∧ _) ↔ _
    exact ⟨And.left, fun exactness =>
      ⟨exactness, (class_zero_iff_exact G a).mpr ⟨φ, exactness⟩⟩⟩
  | inr γ =>
    change (_ ∧ _) ↔ _
    exact ⟨And.left, fun nonzero =>
      ⟨nonzero, (class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩⟩⟩

theorem descent_answer_defect_zero_iff (G : Graph V E) (a : Cochain E k)
    (answer : DescentAnswer G k) :
    descentAnswerDefect G a answer = 0 ↔ answerPasses G a answer := by
  classical
  simp only [descentAnswerDefect, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  exact descent_audit_iff_passes G a answer

theorem scoped_claim_blocks_overread (answer : DescentAnswer G k) :
    ¬ scopedClaim answer .allLocalDataExact := by
  cases answer <;> change (DescentClaim.allLocalDataExact ≠ _) <;> decide

theorem descent_answer_accepted_iff (G : Graph V E) (a : Cochain E k)
    (answer : DescentAnswer G k) :
    ProfileAcceptedAnswer (descentUseProblem G) a answer ↔ answerPasses G a answer := by
  constructor
  · intro accepted
    exact accepted.2.2.1
  · intro pass
    have audit := (descent_audit_iff_passes G a answer).mpr pass
    refine ⟨audit, (descent_answer_defect_zero_iff G a answer).mpr pass, pass, audit,
      ?_, scoped_claim_blocks_overread answer⟩
    cases answer with
    | inl φ => exact pass
    | inr γ => exact period_obstruction G a γ pass

/-- Every actual datum has an accepted positive or negative witness. This is a
classical existence theorem; the defect definition asserts no efficient algorithm. -/
theorem every_datum_has_accepted_answer (G : Graph V E) (a : Cochain E k) :
    ∃ answer, ProfileAcceptedAnswer (descentUseProblem G) a answer := by
  classical
  by_cases zero : classOf (k := k) G a = 0
  · obtain ⟨φ, exactness⟩ := (class_zero_iff_exact G a).mp zero
    exact ⟨.inl φ, (descent_answer_accepted_iff G a _).mpr exactness⟩
  · obtain ⟨γ, periodNonzero⟩ := nonzero_class_has_period G a zero
    exact ⟨.inr γ, (descent_answer_accepted_iff G a _).mpr periodNonzero⟩

theorem descent_use_saturated_iff (G : Graph V E) (a : Cochain E k) :
    ProfileSaturated (descentUseProblem (k := k) G) a ↔ classOf (k := k) G a ≠ 0 := by
  constructor
  · intro saturated zero
    obtain ⟨φ, exactness⟩ := (class_zero_iff_exact G a).mp zero
    exact saturated φ ((potential_defect_zero_iff G a φ).mpr exactness)
  · intro nonzero φ passing
    exact nonzero ((class_zero_iff_exact G a).mpr
      ⟨φ, (potential_defect_zero_iff G a φ).mp passing⟩)

theorem accepted_positive_iff_class_zero (G : Graph V E) (a : Cochain E k) :
    (∃ φ, ProfileAcceptedAnswer (descentUseProblem G) a (.inl φ)) ↔
      classOf (k := k) G a = 0 := by
  simp only [descent_answer_accepted_iff, answerPasses]
  exact (class_zero_iff_exact G a).symm

theorem accepted_negative_iff_class_nonzero (G : Graph V E) (a : Cochain E k) :
    (∃ γ, ProfileAcceptedAnswer (descentUseProblem G) a (.inr γ)) ↔
      classOf (k := k) G a ≠ 0 := by
  simp only [descent_answer_accepted_iff, answerPasses]
  exact (class_nonzero_iff_period G a).symm

theorem accepted_polarities_incompatible (G : Graph V E) (a : Cochain E k)
    (φ : Potential V k) (γ : Cycle G k) :
    ¬ (ProfileAcceptedAnswer (descentUseProblem G) a (.inl φ) ∧
      ProfileAcceptedAnswer (descentUseProblem G) a (.inr γ)) := by
  rintro ⟨positive, negative⟩
  have zero := (accepted_positive_iff_class_zero G a).mp ⟨φ, positive⟩
  exact (accepted_negative_iff_class_nonzero G a).mp ⟨γ, negative⟩ zero

/-- Neither exact nor obstructed data can authorize the registered universal claim. -/
theorem accepted_scoped_claim_true (G : Graph V E) (a : Cochain E k)
    (answer : DescentAnswer G k) (accepted : ProfileAcceptedAnswer (descentUseProblem G) a answer)
    (c : DescentClaim) (claimed : scopedClaim answer c) :
    availableClaim G a c ∧ c ≠ .allLocalDataExact := by
  have pass := (descent_answer_accepted_iff G a answer).mp accepted
  cases answer with
  | inl φ =>
    change c = .thisDatumExact at claimed
    subst c
    exact ⟨⟨φ, pass⟩, by decide⟩
  | inr γ =>
    change c = .thisDatumNonexact at claimed
    subst c
    exact ⟨period_obstruction G a γ pass, by decide⟩

theorem zero_datum_rejects_negative (G : Graph V E) (γ : Cycle G k) :
    ¬ ProfileAcceptedAnswer (descentUseProblem G) (0 : Cochain E k) (.inr γ) := by
  intro accepted
  have nonzero := (descent_answer_accepted_iff G 0 (.inr γ)).mp accepted
  exact nonzero (map_zero γ.val)

/-- Changing from a logical pass test to the literal numerical defect does
not change the actual accepted answer or its polarity. -/
theorem descent_answer_matches_certificate (G : Graph V E) (a : Cochain E k)
    (answer : DescentAnswer G k) :
    ProfileAcceptedAnswer (descentUseProblem G) a answer ↔
      ProfileAcceptedAnswer (descentProfile G) a answer := by
  rw [descent_answer_accepted_iff]
  constructor
  · intro pass
    refine ⟨True.intro, pass, pass, pass, ?_⟩
    cases answer with
    | inl φ => exact pass
    | inr γ => exact period_obstruction G a γ pass
  · intro accepted
    exact accepted.2.1

/-- The literal source problem accepts the very same returned witness as the
constructed obstruction certificate, rather than an unrelated negative answer. -/
theorem obstruction_certificate_returns_literal_answer (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    ∃ answer, RepresentationSAU (obstructionBridge G a) a answer ∧
      ProfileAcceptedAnswer (descentUseProblem G) a answer := by
  obtain ⟨answer, ⟨certificate⟩⟩ := graph_obstruction_sau G a nonzero
  exact ⟨answer, ⟨certificate⟩,
    (descent_answer_matches_certificate G a answer).mpr certificate.resolution⟩

/-- The source cross-case six-field statement is derived on the same actual
obstruction datum and returned closed-chain witness. No field is a caller-chosen proposition. -/
theorem cohomology_six_fields (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    ∃ γ : Cycle G k,
      period γ a ≠ 0 ∧
      ProfileSaturated (descentUseProblem G) a ∧
      Strict (fun _ : Cochain E k => ()) (classOf (k := k) G) ∧
      (¬ ∃ φ, coboundary (k := k) G φ = a) ∧
      (classOf (k := k) G a = 0 ↔ ∃ φ, coboundary (k := k) G φ = a) ∧
      ((∀ cycle : Cycle G k, period cycle a = 0) ↔ ∃ φ, coboundary (k := k) G φ = a) ∧
      ProfileAcceptedAnswer (descentUseProblem G) a (.inr γ) ∧
      RepresentationSAU (obstructionBridge G a) a (.inr γ) ∧
      (obstructionBridge G a).AuditPasses a (.inr γ) ∧
      ¬ (obstructionBridge G a).claimed a (.inr γ) .allLocalDataExact := by
  obtain ⟨γ, periodNonzero⟩ := nonzero_class_has_period G a nonzero
  exact ⟨γ, periodNonzero, (descent_use_saturated_iff G a).mpr nonzero,
    strict_class_interface G a nonzero, period_obstruction G a γ periodNonzero,
    class_zero_iff_exact G a, periods_iff_exact G a,
    (descent_answer_accepted_iff G a _).mpr periodNonzero,
    ⟨obstructionCertificate G a γ periodNonzero⟩,
    negative_audit_passes G a γ periodNonzero, scoped_claim_blocks_overread (.inr γ)⟩

end SixBirdsSAU.Domain.GraphCohomology.ProblemDefinitions
end
