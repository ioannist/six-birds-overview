import SixBirdsSAU.Domain.GaloisRoots

namespace SixBirdsSAU.Domain.GaloisRoots

open Framework Polynomial

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]

structure InvariantReturn (K : Type u) (L : Type v) where
  root : L
  trace : K
  norm : K

def invariantPasses (p : K[X]) (a : InvariantReturn K L) : Prop :=
  aeval a.root p = 0 ∧
    algebraMap K L a.trace = ∑ σ : L ≃ₐ[K] L, σ a.root ∧
    algebraMap K L a.norm = ∏ σ : L ≃ₐ[K] L, σ a.root

def invariantProfile (p : K[X]) : LowerProblemProfile where
  LowerTheory := K
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => K
  Answer := fun _ => InvariantReturn K L
  Defect := fun _ => Prop
  lowerDefect := fun _ a => p.eval a = 0
  answerDefect := fun _ a => invariantPasses p a
  lowerEvaluation := fun _ condition => condition
  visibleOrBridged := fun _ a =>
    a.trace = Algebra.trace K L a.root ∧
      a.norm = Algebra.norm K a.root
  sourcePolicy := fun _ a => aeval a.root p = 0
  auditPolicy := fun _ a =>
    algebraMap K L a.trace = ∑ σ : L ≃ₐ[K] L, σ a.root ∧
      algebraMap K L a.norm = ∏ σ : L ≃ₐ[K] L, σ a.root
  lowerNonclaims := fun _ a => a.root ∉ Set.range (algebraMap K L)

noncomputable def invariantReturn (α : L) : InvariantReturn K L :=
  ⟨α, Algebra.trace K L α, Algebra.norm K α⟩

theorem invariantReturn_passes (p : K[X]) (α : L) (root : aeval α p = 0) :
    invariantPasses p (invariantReturn (K := K) α) :=
  ⟨root, trace_eq_sum_automorphisms (K := K) α, Algebra.norm_eq_prod_automorphisms K α⟩

theorem invariantReturn_accepted (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    ProfileAcceptedAnswer (invariantProfile (L := L) p) () (invariantReturn (K := K) α) :=
  ⟨⟨rfl, rfl⟩, invariantReturn_passes p α root, root,
    ⟨trace_eq_sum_automorphisms (K := K) α, Algebra.norm_eq_prod_automorphisms K α⟩,
    root_not_base p irreducible degree α root⟩

inductive InvariantClaim where
  | traceInBase
  | normInBase
  | rootInBase
  deriving DecidableEq

inductive InvariantSource where
  | rootEquation
  | finiteGaloisLaw
  | traceNormLaw
  deriving DecidableEq

def selectedInvariantClaim (c : InvariantClaim) : Prop := c = .traceInBase ∨ c = .normInBase

noncomputable def invariantBridge (p : K[X]) (α : L) :
    RepresentationContext (invariantProfile (L := L) p) () := by
  classical
  exact {
    State := {x : L // aeval x p = 0}
    Old := K[X]
    New := L
    Structure := L
    Expression := L × L
    Claim := InvariantClaim
    Source := InvariantSource
    oldView := fun _ => p
    newView := fun x => x.val
    expression := fun U => (∑ σ : L ≃ₐ[K] L, σ U, ∏ σ : L ≃ₐ[K] L, σ U)
    lowerRepresentable := fun U => U ∈ Set.range (algebraMap K L)
    returns := fun expression answer =>
      answer.root = α ∧ expression.1 = algebraMap K L answer.trace ∧
        expression.2 = algebraMap K L answer.norm
    available := fun c => match c with
      | .traceInBase => (∑ σ : L ≃ₐ[K] L, σ α) ∈ Set.range (algebraMap K L)
      | .normInBase => (∏ σ : L ≃ₐ[K] L, σ α) ∈ Set.range (algebraMap K L)
      | .rootInBase => False
    permitted := fun c => c ≠ .rootInBase
    claimed := fun _ _ => selectedInvariantClaim
    declaredSources := fun _ => True
    usedSources := fun _ _ _ => True
    admissible := fun U => U = α
    gate := fun _ answer => if invariantPasses p answer then .pass else .fail }

theorem invariant_audit_passes (p : K[X]) (α : L) (root : aeval α p = 0) :
    (invariantBridge p α).AuditPasses α (invariantReturn (K := K) α) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have pass := invariantReturn_passes p α root
    simp [invariantBridge, pass]
  · intro c claim
    change c = .traceInBase ∨ c = .normInBase at claim
    rcases claim with rfl | rfl
    · exact (trace_norm_descend (K := K) α).1
    · exact (trace_norm_descend (K := K) α).2
  · intro _ _
    trivial
  · intro c claim
    change c = .traceInBase ∨ c = .normInBase at claim
    change c ≠ .rootInBase
    rcases claim with rfl | rfl <;> intro impossible <;> cases impossible

def invariantCertificate (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α β : L) (rootα : aeval α p = 0)
    (rootβ : aeval β p = 0) (different : α ≠ β) :
    RepresentationProofPackage (invariantBridge p α) α (invariantReturn (K := K) α) where
  saturation := root_saturation p irreducible degree
  strictness := root_interface_strict (L := L) p α β different rootα rootβ
  nonDescent := root_not_base p irreducible degree α rootα
  auditedDescent :=
    ⟨⟨rfl, (trace_eq_sum_automorphisms (K := K) α).symm,
        (Algebra.norm_eq_prod_automorphisms K α).symm⟩,
      invariantReturn_accepted p irreducible degree α rootα,
      invariant_audit_passes p α rootα⟩
  resolution := invariantReturn_accepted p irreducible degree α rootα
  audit := invariant_audit_passes p α rootα

theorem galois_invariant_sau (p : K[X]) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ (α : L) (answer : InvariantReturn K L),
      RepresentationSAU (invariantBridge p α) α answer := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := splitting_root_pair p separable degree splits
  exact ⟨α, invariantReturn (K := K) α,
    ⟨invariantCertificate p irreducible degree α β rootα rootβ different⟩⟩

omit [FiniteDimensional K L] [IsGalois K L] in
theorem invariant_return_is_not_base_root (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    (invariantReturn (K := K) α).root ∉ Set.range (algebraMap K L) :=
  root_not_base p irreducible degree α root

omit [FiniteDimensional K L] [IsGalois K L] in
theorem splittingField_galois_laws (p : K[X]) [p.IsSplittingField K L]
    (separable : p.Separable) : FiniteDimensional K L ∧ IsGalois K L := by
  constructor
  · exact Polynomial.IsSplittingField.finiteDimensional L p
  · exact IsGalois.of_separable_splitting_field separable

end SixBirdsSAU.Domain.GaloisRoots
