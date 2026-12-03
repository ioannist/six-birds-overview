import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SPT

open Matrix

universe u v w
variable {Z : Type u} {X : Type v} {Y : Type w}

/-- Rectangular stochastic operators, using the repository's row convention. -/
def Stochastic [Fintype X] (M : Matrix Z X ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1)

theorem stochastic_mul [Fintype X] [Fintype Y]
    {A : Matrix Z X ℝ} {B : Matrix X Y ℝ}
    (hA : Stochastic A) (hB : Stochastic B) : Stochastic (A * B) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j))
  · intro i
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.2, mul_one]
    exact hA.2 i

/-- A deterministic lens induces a rectangular stochastic matrix. -/
def lensMatrix [DecidableEq X] (f : Z → X) : Matrix Z X ℝ :=
  fun z x => if f z = x then 1 else 0

theorem lensMatrix_stochastic [Fintype X] [DecidableEq X] (f : Z → X) :
    Stochastic (lensMatrix f) := by
  constructor
  · intro z x
    simp only [lensMatrix]
    split_ifs <;> norm_num
  · intro z
    simp [lensMatrix]

/-- Exact retention is the concrete matrix hypothesis that supplies idempotence
    of the empirical operator; stochasticity alone cannot supply it. -/
theorem matrix_packaging_idempotent_of_retention
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : Matrix Z Z ℝ) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ)
    (h : U * A * Q = 1) : (A * Q * U) * (A * Q * U) = A * Q * U := by
  calc
    (A * Q * U) * (A * Q * U) = (A * Q) * (U * A * Q) * U := by
      simp only [Matrix.mul_assoc]
    _ = A * Q * U := by rw [h, Matrix.mul_one]

/-- Every exact fiber-supported stochastic lift is a right inverse to its lens. -/
theorem fiberLift_right_inverse [Fintype Z] [Fintype X] [DecidableEq X]
    (f : Z → X) (U : Matrix X Z ℝ) (hU : Stochastic U)
    (hs : ∀ x z, f z ≠ x → U x z = 0) : U * lensMatrix f = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.mul_apply, lensMatrix, Matrix.one_apply_eq]
    calc
      (∑ z, U x z * (if f z = x then 1 else 0)) = ∑ z, U x z := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : f z = x
        · simp [hz]
        · simp [hz, hs x z hz]
      _ = 1 := hU.2 x
  · simp only [Matrix.mul_apply, lensMatrix, Matrix.one_apply_ne hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : f z = y
    · have hzx : f z ≠ x := by
        intro hzx
        exact hxy (hzx.symm.trans hz)
      simp [hs x z hzx]
    · simp [hz]

theorem stochastic_one [Fintype Z] [DecidableEq Z] :
    Stochastic (1 : Matrix Z Z ℝ) := by
  constructor
  · intro i j
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  · intro i
    simp [Matrix.one_apply]

theorem stochastic_pow [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℝ}
    (hA : Stochastic A) (τ : ℕ) : Stochastic (A ^ τ) := by
  induction τ with
  | zero => simpa using (stochastic_one (Z := Z))
  | succ τ ih =>
    rw [pow_succ]
    exact stochastic_mul ih hA

/-- The empirical constructor is a genuine stochastic endomap; exact
    idempotence remains a separate retention obligation. -/
theorem empirical_stochastic [Fintype Z] [Fintype X] [DecidableEq Z] [DecidableEq X]
    {P : Matrix Z Z ℝ} (hP : Stochastic P) (f : Z → X)
    {U : Matrix X Z ℝ} (hU : Stochastic U) (τ : ℕ) :
    Stochastic (P ^ τ * lensMatrix f * U) :=
  stochastic_mul (stochastic_mul (stochastic_pow hP τ) (lensMatrix_stochastic f)) hU

end SPT
