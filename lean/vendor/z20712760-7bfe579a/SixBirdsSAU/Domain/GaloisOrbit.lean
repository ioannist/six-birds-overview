import SixBirdsSAU.Domain.GaloisRoots
import Mathlib.FieldTheory.Minpoly.ConjRootClass

namespace SixBirdsSAU.Domain.GaloisRoots

open Polynomial
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L]

noncomputable def orbitFinset (α : L) : Finset L := by
  classical
  exact Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α)

noncomputable def orbitPolynomial (α : L) : L[X] :=
  ∏ β ∈ orbitFinset (K := K) α, (X - C β)

omit [IsGalois K L] in
theorem orbitFinset_mem (α β : L) : β ∈ orbitFinset (K := K) α ↔
    β ∈ MulAction.orbit (L ≃ₐ[K] L) α := by
  classical
  simp [orbitFinset, MulAction.mem_orbit_iff]

omit [FiniteDimensional K L] in
theorem rootSet_eq_orbit (α : L) : (minpoly K α).rootSet L =
    MulAction.orbit (L ≃ₐ[K] L) α := by
  have integral : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  ext β
  rw [mem_rootSet]
  simp only [minpoly.ne_zero integral, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro root
    have same := (minpoly.eq_iff_aeval_minpoly_eq_zero integral).mpr root
    exact (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mp same.symm
  · intro orbit
    have same := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mpr orbit
    exact (minpoly.eq_iff_aeval_minpoly_eq_zero integral).mp same.symm

theorem orbitPolynomial_eq_minpoly (α : L) :
    orbitPolynomial (K := K) α = (minpoly K α).map (algebraMap K L) := by
  classical
  let conjugates := ConjRootClass.mk K α
  have finite : Finite conjugates.carrier := by
    rw [← ConjRootClass.rootSet_minpoly_eq_carrier]
    infer_instance
  letI : Fintype conjugates.carrier := Fintype.ofFinite _
  have product := ConjRootClass.minpoly.map_eq_prod conjugates
  rw [ConjRootClass.minpoly_mk] at product
  have same : orbitFinset (K := K) α = conjugates.carrier.toFinset := by
    ext β
    rw [orbitFinset_mem, Set.mem_toFinset, ← ConjRootClass.rootSet_minpoly_eq_carrier,
      ConjRootClass.minpoly_mk, rootSet_eq_orbit]
  simpa only [orbitPolynomial, same] using product.symm

theorem orbit_polynomials_descend (α : L) :
    (∀ n, (orbitPolynomial (K := K) α).coeff n ∈ Set.range (algebraMap K L)) ∧
    (∀ p : K[X], Irreducible p → p.Monic → aeval α p = 0 →
      orbitPolynomial (K := K) α = p.map (algebraMap K L)) := by
  constructor
  · intro n
    rw [orbitPolynomial_eq_minpoly, coeff_map]
    exact ⟨(minpoly K α).coeff n, rfl⟩
  · intro p irreducible monic root
    rw [orbitPolynomial_eq_minpoly, minpoly.eq_of_irreducible_of_monic irreducible root monic]

omit [IsGalois K L] in
/-- The orbit product uses each distinct conjugate once. Counting every
automorphism instead would repeat fixed roots and give a different polynomial. -/
theorem orbit_multiplicity_control [Nontrivial (L ≃ₐ[K] L)] :
    orbitPolynomial (K := K) (0 : L) = X ∧
      (∏ σ : L ≃ₐ[K] L, (X - C (σ (0 : L)))) ≠ orbitPolynomial (K := K) (0 : L) := by
  classical
  have orbitZero : orbitFinset (K := K) (0 : L) = {0} := by
    simp only [orbitFinset, map_zero]
    exact Finset.image_const Finset.univ_nonempty 0
  have polynomialZero : orbitPolynomial (K := K) (0 : L) = X := by
    simp [orbitPolynomial, orbitZero]
  refine ⟨polynomialZero, ?_⟩
  intro same
  have cardinal := Fintype.one_lt_card (α := L ≃ₐ[K] L)
  have degree := congrArg Polynomial.natDegree same
  simp [polynomialZero] at degree
  omega

omit [IsGalois K L] [FiniteDimensional K L] in
/-- Actual factorization by a finite set makes distinctness explicit and
represents every root, over any splitting extension, without a Galois premise. -/
theorem splitting_closes_upstairs (p : K[X]) (monic : p.Monic) (separable : p.Separable)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ roots : Finset L, roots.card = p.natDegree ∧
      p.map (algebraMap K L) = ∏ α ∈ roots, (X - C α) ∧
      ∀ α : L, α ∈ roots ↔ aeval α p = 0 := by
  classical
  obtain ⟨roots, factorization⟩ := Polynomial.exists_finset_of_splits
    (algebraMap K L) separable splits
  have factorization' : p.map (algebraMap K L) = ∏ α ∈ roots, (X - C α) := by
    simpa only [monic.leadingCoeff, map_one, C_1, one_mul] using factorization
  have degree := congrArg Polynomial.natDegree factorization'
  simp only [Polynomial.natDegree_map, Polynomial.natDegree_finset_prod_X_sub_C_eq_card] at degree
  refine ⟨roots, degree.symm, factorization', ?_⟩
  intro α
  rw [← Polynomial.eval_map_algebraMap, factorization']
  simp [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end SixBirdsSAU.Domain.GaloisRoots
