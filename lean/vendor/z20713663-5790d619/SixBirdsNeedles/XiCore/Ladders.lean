import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact propagation weights and a genuine vanishing-defect limit theorem.
These are bounds in the declared common response space. A return estimate is
separate data if that space weakens the original readout.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace SixBirdsNeedles.XiCore.Ladders

/-- Transport/contraction memory between two stages. -/
def weight (a : ℕ → ℝ) (i n : ℕ) : ℝ := ∏ k ∈ Finset.Ico i n, a k

/-- The defect injected at j is multiplied only by the later stage factors. -/
def accumulated (a e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, weight a (j + 1) n * e j

theorem weight_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (i n : ℕ) :
    0 ≤ weight a i n := Finset.prod_nonneg (fun j _ => ha j)

theorem weight_succ (a : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    weight a i (n + 1) = a n * weight a i n := by
  simpa [weight, mul_comm] using Finset.prod_Ico_succ_top hi a

theorem accumulated_succ (a e : ℕ → ℝ) (n : ℕ) :
    accumulated a e (n + 1) = a n * accumulated a e n + e n := by
  rw [accumulated, Finset.sum_range_succ]
  simp only [weight, Finset.Ico_self, Finset.prod_empty, one_mul]
  rw [accumulated, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← weight, weight_succ a (by simpa using Finset.mem_range.mp hj)]
  ring

/-- Discrete Gronwall with the full weighted defect convolution. -/
theorem propagation_bound (r a e : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j, r (j + 1) ≤ a j * r j + e j) (n : ℕ) :
    r n ≤ weight a 0 n * r 0 + accumulated a e n := by
  induction n with
  | zero => simp [weight, accumulated]
  | succ n ih =>
    rw [weight_succ a (Nat.zero_le n), accumulated_succ]
    have h := mul_le_mul_of_nonneg_left ih (ha n)
    nlinarith [hstep n]

/-- Explicit boundedness from a uniform bound on all propagation weights and defect sums. -/
theorem uniform_bound (r a e : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (he : ∀ j, 0 ≤ e j) (hr : 0 ≤ r 0)
    (hstep : ∀ j, r (j + 1) ≤ a j * r j + e j)
    {P B : ℝ} (hP : 0 ≤ P) (hw : ∀ i n, i ≤ n → weight a i n ≤ P)
    (hB : ∀ n, ∑ j ∈ Finset.range n, e j ≤ B) (n : ℕ) : r n ≤ P * (r 0 + B) := by
  have hd : accumulated a e n ≤ P * B := by
    calc
      accumulated a e n ≤ ∑ j ∈ Finset.range n, P * e j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hw (j + 1) n (by simpa using Finset.mem_range.mp hj)) (he j)
      _ = P * ∑ j ∈ Finset.range n, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ P * B := mul_le_mul_of_nonneg_left (hB n) hP
  have h0 := mul_le_mul_of_nonneg_right (hw 0 n (Nat.zero_le n)) hr
  nlinarith [propagation_bound r a e ha hstep n]

/-- All tail memories must vanish: a zero factor before an injected defect is insufficient. -/
theorem accumulated_tendsto_zero (a e : ℕ → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (he0 : ∀ j, 0 ≤ e j) (he : Summable e)
    (hforget : ∀ i, Tendsto (weight a i) atTop (𝓝 0)) :
    Tendsto (accumulated a e) atTop (𝓝 0) := by
  let f : ℕ → ℕ → ℝ := fun n j => if j < n then weight a (j + 1) n * e j else 0
  have hf (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 0) := by
    have h := (hforget (j + 1)).mul_const (e j)
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [f, hn]
  have hb : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ e j := by
    apply Eventually.of_forall
    intro n j
    by_cases hj : j < n
    · have hw0 := weight_nonneg ha0 (j + 1) n
      have hw1 : weight a (j + 1) n ≤ 1 :=
        Finset.prod_le_one (fun k _ => ha0 k) (fun k _ => ha1 k)
      simp only [f, if_pos hj, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (he0 j))]
      exact mul_le_of_le_one_left (he0 j) hw1
    · simp [f, hj, he0 j]
  have hs := tendsto_tsum_of_dominated_convergence he hf hb
  simp only [tsum_zero] at hs
  have heq (n : ℕ) : (∑' j, f n j) = accumulated a e n := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [f, Finset.mem_range.mp hj]
    · intro j hj
      have hj' : ¬ j < n := by simpa using hj
      simp [f, hj']
  simpa only [heq] using hs

/-- Vanishing memory and summable defects imply collapse when every injection is eventually forgotten. -/
theorem collapse (r a e : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (he0 : ∀ j, 0 ≤ e j) (he : Summable e)
    (hforget : ∀ i, Tendsto (weight a i) atTop (𝓝 0))
    (hstep : ∀ j, r (j + 1) ≤ a j * r j + e j) : Tendsto r atTop (𝓝 0) := by
  apply squeeze_zero hr (propagation_bound r a e ha0 hstep)
  have h := ((hforget 0).mul_const (r 0)).add
    (accumulated_tendsto_zero a e ha0 ha1 he0 he hforget)
  simpa using h

/-- For inflation factors, a bound on initial products controls every later propagation weight. -/
theorem tails_bounded_by_prefix (a : ℕ → ℝ) (ha : ∀ j, 1 ≤ a j)
    {P : ℝ} (hP : ∀ n, weight a 0 n ≤ P) :
    ∀ i n, i ≤ n → weight a i n ≤ P := by
  intro i n hin
  have hp : 1 ≤ weight a 0 i := by
    have h := Finset.prod_le_prod (s := Finset.Ico 0 i)
      (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun j _ => ha j)
    simpa [weight] using h
  have ht : 0 ≤ weight a i n := weight_nonneg (fun j => (ha j).trans' zero_le_one) i n
  have heq : weight a 0 i * weight a i n = weight a 0 n :=
    Finset.prod_Ico_consecutive a (Nat.zero_le i) hin
  calc
    weight a i n ≤ weight a 0 i * weight a i n := by nlinarith
    _ = weight a 0 n := heq
    _ ≤ P := hP n

/-- The appendix's inflation/summable-defect ladder, with finite-product meaning explicit. -/
theorem inflation_uniform_bound (r a e : ℕ → ℝ) (ha : ∀ j, 1 ≤ a j)
    (he0 : ∀ j, 0 ≤ e j) (he : Summable e) (hr : 0 ≤ r 0)
    (hstep : ∀ j, r (j + 1) ≤ a j * r j + e j)
    {P : ℝ} (hP : ∀ n, weight a 0 n ≤ P) (n : ℕ) :
    r n ≤ P * (r 0 + ∑' j, e j) := by
  have hp : 0 ≤ P := by have := hP 0; simp [weight] at this; linarith
  exact uniform_bound r a e (fun j => (ha j).trans' zero_le_one) he0 hr hstep hp
    (tails_bounded_by_prefix a ha hP) (fun n => Summable.sum_le_tsum _ (fun j _ => he0 j) he) n

/-- When every factor is strictly positive, loss of the initial memory implies loss of each tail. -/
theorem all_tails_vanish (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (h0 : Tendsto (weight a 0) atTop (𝓝 0)) :
    ∀ i, Tendsto (weight a i) atTop (𝓝 0) := by
  intro i
  have hp : 0 < weight a 0 i := Finset.prod_pos (fun j _ => ha j)
  have ht := h0.const_mul (weight a 0 i)⁻¹
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  have heq : weight a 0 i * weight a i n = weight a 0 n :=
    Finset.prod_Ico_consecutive a (Nat.zero_le i) hn
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- Strict contraction ladder with the concrete sufficient condition of summable defects. -/
theorem strict_collapse (r a e : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (ha0 : ∀ j, 0 < a j) (ha1 : ∀ j, a j ≤ 1)
    (he0 : ∀ j, 0 ≤ e j) (he : Summable e)
    (h0 : Tendsto (weight a 0) atTop (𝓝 0))
    (hstep : ∀ j, r (j + 1) ≤ a j * r j + e j) : Tendsto r atTop (𝓝 0) :=
  collapse r a e hr (fun j => (ha0 j).le) ha1 he0 he (all_tails_vanish a ha0 h0) hstep

end SixBirdsNeedles.XiCore.Ladders
