import GeneratorCurrency.Core
import Mathlib.Tactic

namespace GeneratorCurrency

/-- D3-T2.1: a skew Hamiltonian factor forces the infinitesimal matrix identity. -/
theorem T2_1_generator_identity {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : S.transpose = S) (hJ : IsSkew J) :
    (J * S).transpose * S + S * (J * S) = 0 := by
  rw [Matrix.transpose_mul, hS, hJ]
  simp [Matrix.mul_assoc]

/-- D3-T2.3: a vector in the kernel of storage is in the kernel of every
factorization through that storage. -/
theorem T2_3_kernel_obstruction {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (e : n → ℚ) (he : S.mulVec e = 0) :
    (J * S).mulVec e = 0 := by
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

/-- D3-T2.2: a nondegenerate conserved symmetric form determines a skew
Hamiltonian factor. -/
theorem T2_2_converse {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) (hS : S.transpose = S) (hdet : S.det ≠ 0)
    (hAS : A.transpose * S + S * A = 0) :
    IsSkew (A * S⁻¹) ∧ A = (A * S⁻¹) * S := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  have hright : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  have hleft : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have ht : (S⁻¹).transpose = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS]
  constructor
  · unfold IsSkew
    rw [Matrix.transpose_mul, ht]
    have hz : S⁻¹ * A.transpose = -(A * S⁻¹) := by
      have h := congrArg (fun M : Matrix n n ℚ => S⁻¹ * M * S⁻¹) hAS
      simp only [mul_add, add_mul, mul_assoc] at h
      simp [← Matrix.mul_assoc, hright] at h
      rw [Matrix.mul_assoc (S⁻¹ * A.transpose) S S⁻¹, hleft, mul_one] at h
      exact eq_neg_of_add_eq_zero_left h
    exact hz
  · rw [Matrix.mul_assoc, hright, mul_one]

end GeneratorCurrency
