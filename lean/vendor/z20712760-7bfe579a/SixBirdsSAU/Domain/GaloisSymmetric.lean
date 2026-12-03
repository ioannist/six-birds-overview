import SixBirdsSAU.Domain.GaloisOrbit
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SixBirdsSAU.Domain.GaloisRoots

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {σ : Type w} [Fintype σ]

open Polynomial

/-- Coefficient comparison for the actual complete root family. Root
multiplicities are retained, so separability is unnecessary for this law. -/
theorem elementary_symmetric_formula (p : K[X]) (roots : σ → L)
    (factorization : p.map (algebraMap K L) = ∏ i : σ, (X - C (roots i)))
    (j : ℕ) (bound : j ≤ Fintype.card σ) :
    MvPolynomial.aeval roots (MvPolynomial.esymm σ K j) =
      algebraMap K L ((-1 : K) ^ j * p.coeff (Fintype.card σ - j)) := by
  classical
  let family : Multiset L := Finset.univ.val.map roots
  have card : family.card = Fintype.card σ := by simp [family]
  have product : (family.map (fun r => X - C r)).prod = p.map (algebraMap K L) := by
    simpa only [family, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
      factorization.symm
  have vieta := Multiset.prod_X_sub_C_coeff family
    (k := Fintype.card σ - j) (by rw [card]; omega)
  rw [product, card, Nat.sub_sub_self bound, Polynomial.coeff_map] at vieta
  have sign : (-1 : L) ^ j * (-1 : L) ^ j = 1 := by
    rw [← mul_pow]
    simp
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  change family.esymm j = _
  rw [map_mul, map_pow, map_neg, map_one]
  calc
    family.esymm j = ((-1 : L) ^ j * (-1 : L) ^ j) * family.esymm j := by rw [sign, one_mul]
    _ = (-1 : L) ^ j * (algebraMap K L (p.coeff (Fintype.card σ - j))) := by
      rw [mul_assoc, ← vieta]

/-- The fundamental theorem is applied to actual symmetric multivariable
polynomials, then evaluated at actual elementary symmetric values in the base. -/
theorem symmetric_polynomial_descent (p : K[X]) (roots : σ → L)
    (factorization : p.map (algebraMap K L) = ∏ i : σ, (X - C (roots i)))
    (expression : MvPolynomial σ K) (symmetric : expression.IsSymmetric) :
    MvPolynomial.aeval roots expression ∈ Set.range (algebraMap K L) := by
  classical
  let n := Fintype.card σ
  obtain ⟨q, presentation⟩ := MvPolynomial.esymmAlgHom_surjective (σ := σ) K
    (n := n) (le_refl n) ⟨expression, symmetric⟩
  have polynomialPresentation :
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm σ K (i.val + 1)) q = expression := by
    exact (MvPolynomial.esymmAlgHom_apply q).symm.trans (congrArg Subtype.val presentation)
  let values : Fin n → K := fun i => (-1 : K) ^ (i.val + 1) * p.coeff (n - (i.val + 1))
  have composition : (MvPolynomial.aeval roots).comp
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm σ K (i.val + 1))) =
      (Algebra.ofId K L).comp (MvPolynomial.aeval values) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Algebra.ofId_apply]
    exact elementary_symmetric_formula p roots factorization (i.val + 1) (by omega)
  refine ⟨MvPolynomial.aeval values q, ?_⟩
  rw [← polynomialPresentation]
  exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] L => f q) composition.symm

theorem symmetric_descent (p : K[X]) (roots : σ → L)
    (factorization : p.map (algebraMap K L) = ∏ i : σ, (X - C (roots i))) :
    (∀ j : ℕ, j ≤ Fintype.card σ →
      MvPolynomial.aeval roots (MvPolynomial.esymm σ K j) =
        algebraMap K L ((-1 : K) ^ j * p.coeff (Fintype.card σ - j))) ∧
    (∀ expression : MvPolynomial σ K, expression.IsSymmetric →
      MvPolynomial.aeval roots expression ∈ Set.range (algebraMap K L)) := by
  exact ⟨elementary_symmetric_formula p roots factorization,
    symmetric_polynomial_descent p roots factorization⟩

/-- Supply the complete root family from actual monic separable splitting,
then derive the elementary formula and every symmetric-polynomial descent. -/
theorem symmetric_descent_from_splitting (p : K[X]) (monic : p.Monic)
    (separable : p.Separable) (splits : (p.map (algebraMap K L)).Splits) :
    ∃ roots : Finset L, roots.card = p.natDegree ∧
      (∀ α : L, α ∈ roots ↔ aeval α p = 0) ∧
      (∀ j : ℕ, j ≤ roots.card →
        MvPolynomial.aeval (fun α : roots => (α : L)) (MvPolynomial.esymm roots K j) =
          algebraMap K L ((-1 : K) ^ j * p.coeff (roots.card - j))) ∧
      (∀ expression : MvPolynomial roots K, expression.IsSymmetric →
        MvPolynomial.aeval (fun α : roots => (α : L)) expression ∈
          Set.range (algebraMap K L)) := by
  classical
  obtain ⟨roots, cardinal, factorization, rootEquations⟩ :=
    splitting_closes_upstairs p monic separable splits
  have product : p.map (algebraMap K L) =
      ∏ α : roots, (X - C (α : L)) := by
    exact factorization.trans (Finset.prod_coe_sort roots (fun α : L => X - C α)).symm
  have conclusions := symmetric_descent p (fun α : roots => (α : L)) product
  refine ⟨roots, cardinal, rootEquations, ?_, conclusions.2⟩
  simpa only [Fintype.card_coe] using conclusions.1

/-- Beyond the root-family size, the elementary polynomial is zero; the
coefficient formula with truncated natural subtraction would be false. -/
theorem elementary_index_control :
    MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) (MvPolynomial.esymm (Fin 0) ℚ 1) = 0 ∧
    MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) (MvPolynomial.esymm (Fin 0) ℚ 1) ≠
      (-1 : ℚ) ^ 1 * (1 : ℚ[X]).coeff (0 - 1) := by
  have empty : Finset.powersetCard 1 (∅ : Finset (Fin 0)) = ∅ := by decide
  norm_num [MvPolynomial.esymm, empty]

/-- Repeated roots still have the ordinary elementary values. Separability
is not needed for the actual coefficient-comparison mechanism. -/
theorem repeated_root_control (a : ℚ) :
    MvPolynomial.aeval (fun _ : Fin 2 => a) (MvPolynomial.esymm (Fin 2) ℚ 1) = 2 * a ∧
    MvPolynomial.aeval (fun _ : Fin 2 => a) (MvPolynomial.esymm (Fin 2) ℚ 2) = a * a := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have family : Finset.univ.val.map (fun _ : Fin 2 => a) = a ::ₘ {a} := by
    simp [Multiset.replicate_succ]
  rw [family, Multiset.esymm_pair_one, Multiset.esymm_pair_two, two_mul]
  exact ⟨rfl, rfl⟩

end SixBirdsSAU.Domain.GaloisRoots
