import SPT.LagTwoAuditBoundary

namespace SPT

open Matrix

universe u
variable {Z : Type u}

/-- Powers preserve detailed balance by a finite-sum induction. The weight
    may vanish; no positivity, stochasticity, or spectral theorem is assumed. -/
theorem detailedBalance_pow [Fintype Z] [DecidableEq Z]
    (w : Z → ℝ) (R : Matrix Z Z ℝ) (hDB : DetailedBalance w R) (n : ℕ) :
    DetailedBalance w (R ^ n) := by
  induction n with
  | zero =>
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro x y
    calc
      w x * (R ^ (n + 1)) x y = ∑ z, (w x * (R ^ n) x z) * R z y := by
        simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = ∑ z, (w y * R y z) * (R ^ n) z x := by
        apply Finset.sum_congr rfl
        intro z _
        rw [ih x z]
        calc
          _ = (w z * R z y) * (R ^ n) z x := by ring
          _ = _ := by rw [hDB z y]
      _ = w y * (R ^ (n + 1)) y x := by
        simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring

/-- The weighted inner product is symmetric under a reversible operator. -/
theorem reversible_weighted_adjoint [Fintype Z]
    (w : Z → ℝ) (R : Matrix Z Z ℝ) (hDB : DetailedBalance w R)
    (f g : Z → ℝ) :
    (∑ x, w x * f x * (R *ᵥ g) x) = ∑ y, w y * (R *ᵥ f) y * g y := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (w x * R x y) * f x * g y := by ring
    _ = _ := by rw [hDB x y]; ring

/-- A zero weighted square gives weighted pointwise zero, without dividing by
    the weight or deleting its zero-mass states. -/
theorem weighted_square_zero [Fintype Z] (w g : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (h : (∑ z, w z * g z ^ 2) = 0) (z : Z) :
    w z * g z = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (hw y) (sq_nonneg _))).mp h z (Finset.mem_univ z)
  rcases mul_eq_zero.mp hz with hwz | hgz
  · rw [hwz, zero_mul]
  · rw [sq_eq_zero_iff.mp hgz, mul_zero]

/-- Reversibility rules out nilpotent loss on the weighted carrier: annihilation
    by any positive power already implies annihilation by the first power. -/
theorem reversible_power_weighted_null [Fintype Z] [DecidableEq Z]
    (w : Z → ℝ) (R : Matrix Z Z ℝ) (hw : ∀ z, 0 ≤ w z)
    (hDB : DetailedBalance w R) (g : Z → ℝ) (n : ℕ)
    (hnull : ∀ z, w z * ((R ^ (n + 1)) *ᵥ g) z = 0) :
    ∀ z, w z * (R *ᵥ g) z = 0 := by
  induction n with
  | zero => simpa using hnull
  | succ n ih =>
    apply ih
    let f := (R ^ n) *ᵥ g
    have hs : (∑ z, w z * ((R ^ (n + 1)) *ᵥ g) z ^ 2) = 0 := by
      calc
        _ = ∑ z, w z * (R *ᵥ f) z ^ 2 := by
          simp only [f, Matrix.mulVec_mulVec, ← pow_succ']
        _ = ∑ z, w z * f z * (R *ᵥ (R *ᵥ f)) z := by
          have ha := reversible_weighted_adjoint w R hDB f (R *ᵥ f)
          simpa only [pow_two, mul_assoc] using ha.symm
        _ = 0 := by
          have hpow : R *ᵥ (R *ᵥ f) = (R ^ (n + 1 + 1)) *ᵥ g := by
            simp only [f, Matrix.mulVec_mulVec, ← pow_succ']
          rw [hpow]
          apply Finset.sum_eq_zero
          intro z _
          calc
            _ = f z * (w z * ((R ^ (n + 1 + 1)) *ᵥ g) z) := by ring
            _ = 0 := by rw [hnull z, mul_zero]
    exact weighted_square_zero w _ hw hs

/-- Detailed balance transports a row density through the same column action.
    This equality also holds on zero-weight states. -/
theorem reversible_row_density [Fintype Z] (w g : Z → ℝ)
    (R : Matrix Z Z ℝ) (hDB : DetailedBalance w R) (z : Z) :
    ((fun y => w y * g y) ᵥ* R) z = w z * (R *ᵥ g) z := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (w y * R y z) * g y := by ring
    _ = _ := by rw [hDB y z]; ring

/-- Any signed row supported by a nonnegative reversible weight that vanishes
    after a positive power already vanishes after one step. This is a derived
    nullspace statement, not a diagonalization or nonsingular-weight premise. -/
theorem reversible_row_power_null [Fintype Z] [DecidableEq Z]
    (w d : Z → ℝ) (R : Matrix Z Z ℝ) (hw : ∀ z, 0 ≤ w z)
    (hDB : DetailedBalance w R) (hsupport : ∀ z, w z = 0 → d z = 0)
    (n : ℕ) (hnull : d ᵥ* (R ^ (n + 1)) = 0) : d ᵥ* R = 0 := by
  let g : Z → ℝ := fun z => d z / w z
  have hd : (fun z => w z * g z) = d := by
    funext z
    by_cases hz : w z = 0
    · simp [hz, hsupport z hz]
    · exact mul_div_cancel₀ (d z) hz
  have hweighted : ∀ z, w z * ((R ^ (n + 1)) *ᵥ g) z = 0 := by
    intro z
    rw [← reversible_row_density w g _ (detailedBalance_pow w R hDB _) z, hd, hnull]
    rfl
  have hf := reversible_power_weighted_null w R hw hDB g n hweighted
  funext z
  rw [← hd, reversible_row_density w g R hDB z]
  exact hf z

end SPT
