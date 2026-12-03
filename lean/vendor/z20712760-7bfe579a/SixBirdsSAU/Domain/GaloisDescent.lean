import SixBirdsSAU.Domain.GaloisOrbit

namespace SixBirdsSAU.Domain.GaloisRoots

open Polynomial
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L]

/-- The unique base scalar is derived from the actual fixed-field theorem. -/
theorem fixed_scalar_unique (x : L) :
    (∃! a : K, algebraMap K L a = x) ↔ ∀ σ : L ≃ₐ[K] L, σ x = x := by
  constructor
  · rintro ⟨a, rfl, _⟩ σ
    exact σ.commutes a
  · intro fixed
    obtain ⟨a, equal⟩ := (fixed_field_audit x).mpr fixed
    exact ⟨a, equal, fun b hb => (algebraMap K L).injective (hb.trans equal.symm)⟩

/-- The actual intermediate fixed field is the base field; trace and norm
are the stated sums and products, with their unique base-field representatives. -/
theorem exact_invariant_descent :
    IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ ∧
    (∀ x : L, (∃! a : K, algebraMap K L a = x) ↔ ∀ σ : L ≃ₐ[K] L, σ x = x) ∧
    (∀ x : L,
      algebraMap K L (Algebra.trace K L x) = ∑ σ : L ≃ₐ[K] L, σ x ∧
      algebraMap K L (Algebra.norm K x) = ∏ σ : L ≃ₐ[K] L, σ x) := by
  refine ⟨IsGalois.fixedField_top, fixed_scalar_unique, ?_⟩
  intro x
  exact ⟨trace_eq_sum_automorphisms (K := K) x,
    Algebra.norm_eq_prod_automorphisms K x⟩

/-- Individual roots and invariant audits are kept separate. The root lies
outside the base field; its orbit polynomial and trace/norm have actual
base-field representatives, as does every fixed expression evaluated at it. -/
theorem invariant_descent_profile (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α : L) (root : aeval α p = 0) :
    α ∉ Set.range (algebraMap K L) ∧
    (∃! q : K[X], q.map (algebraMap K L) = orbitPolynomial (K := K) α) ∧
    (algebraMap K L (Algebra.trace K L α) = ∑ σ : L ≃ₐ[K] L, σ α) ∧
    (algebraMap K L (Algebra.norm K α) = ∏ σ : L ≃ₐ[K] L, σ α) ∧
    (∀ expression : L → L, (∀ σ : L ≃ₐ[K] L, σ (expression α) = expression α) →
      ∃! a : K, algebraMap K L a = expression α) := by
  refine ⟨root_not_base p irreducible degree α root, ?_,
    trace_eq_sum_automorphisms (K := K) α,
    Algebra.norm_eq_prod_automorphisms K α, ?_⟩
  · refine ⟨minpoly K α, (orbitPolynomial_eq_minpoly α).symm, ?_⟩
    intro q equal
    apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    exact equal.trans (orbitPolynomial_eq_minpoly α)
  · intro expression fixed
    exact (fixed_scalar_unique (expression α)).mpr fixed

end SixBirdsSAU.Domain.GaloisRoots
