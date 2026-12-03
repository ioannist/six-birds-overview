import SixBirds.EntropyPositivity

open Matrix Finset

namespace SixBirds

noncomputable section

/-- Exact real-valued versions of the Python kernels, not rounded decimals. -/
def canonicalK0 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 300 : ℝ) • !![172, 118, 10; 118, 172, 10; 10, 10, 280]

def canonicalK1 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 300 : ℝ) • !![280, 10, 10; 10, 172, 118; 10, 118, 172]

def uniform3 : Fin 3 → ℝ := fun _ => 1 / 3

theorem probability_uniform3 : probability uniform3 := by
  constructor
  · intro i; norm_num [uniform3]
  · norm_num [uniform3, Fin.sum_univ_succ]

theorem stochastic_canonicalK0 : stochastic canonicalK0 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [canonicalK0]
  · intro i; fin_cases i <;> norm_num [canonicalK0, Fin.sum_univ_succ]

theorem stochastic_canonicalK1 : stochastic canonicalK1 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [canonicalK1]
  · intro i; fin_cases i <;> norm_num [canonicalK1, Fin.sum_univ_succ]

theorem detailedBalance_canonicalK0 : detailedBalance uniform3 canonicalK0 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [canonicalK0, uniform3]

theorem detailedBalance_canonicalK1 : detailedBalance uniform3 canonicalK1 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [canonicalK1, uniform3]

theorem canonical_commutator_entry :
    (canonicalK0 * canonicalK1 - canonicalK1 * canonicalK0) 0 1 = -(81 / 625 : ℝ) := by
  norm_num [canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem canonical_noncommuting : canonicalK0 * canonicalK1 ≠ canonicalK1 * canonicalK0 := by
  intro h
  have he := canonical_commutator_entry
  rw [h, sub_self] at he
  norm_num at he

/-- The norm used in this repository is the maximum absolute entry, not the
    operator infinity norm. Every entry is bounded, and entry (0,1) attains it. -/
theorem canonical_commutator_bound :
    ∀ i j, |(canonicalK0 * canonicalK1 - canonicalK1 * canonicalK0) i j| ≤ (81 / 625 : ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem canonical_strobe_not_reversible :
    ¬ detailedBalance uniform3 (canonicalK0 * canonicalK1) := by
  intro h
  have he := h 0 1
  norm_num [uniform3, canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ] at he

theorem canonical_strobe_positive_entries :
    ∀ i j, 0 < (canonicalK0 * canonicalK1) i j := by
  intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem stochastic_canonical_strobe : stochastic (canonicalK0 * canonicalK1) := by
  constructor
  · intro i j; exact (canonical_strobe_positive_entries i j).le
  · intro i; fin_cases i <;>
      norm_num [canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem stationary_canonical_strobe : stationary uniform3 (canonicalK0 * canonicalK1) := by
  intro j; fin_cases j <;>
    norm_num [uniform3, canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem reciprocalSupport_canonical_strobe :
    reciprocalSupport uniform3 (canonicalK0 * canonicalK1) := by
  intro i j
  have h i j : 0 < uniform3 i * (canonicalK0 * canonicalK1) i j :=
    mul_pos (by norm_num [uniform3]) (canonical_strobe_positive_entries i j)
  exact iff_of_false (h i j).ne' (h j i).ne'

/-- Strict positivity is proved using exact unequal fluxes, with no numerical
    approximation of logarithms and no assumed positivity certificate. -/
theorem finiteEPR_canonical_strobe_pos :
    0 < finiteEPR uniform3 (canonicalK0 * canonicalK1) := by
  apply finiteEPR_pos_of_unequal_flux _ _ probability_uniform3.1
    stochastic_canonical_strobe.1 reciprocalSupport_canonical_strobe 0 1
  all_goals norm_num [uniform3, canonicalK0, canonicalK1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem finiteEPR_canonical_strobe_formula :
    finiteEPR uniform3 (canonicalK0 * canonicalK1) =
      (27 / 625 : ℝ) * (2 * Real.log (2905 / 1933) + Real.log (1447 / 475)) := by
  have h1 : Real.log (1933 / 2905 : ℝ) = -Real.log (2905 / 1933) := by
    rw [show (1933 / 2905 : ℝ) = (2905 / 1933)⁻¹ by norm_num, Real.log_inv]
  have h2 : Real.log (475 / 1447 : ℝ) = -Real.log (1447 / 475) := by
    rw [show (475 / 1447 : ℝ) = (1447 / 475)⁻¹ by norm_num, Real.log_inv]
  norm_num [finiteEPR, Fin.sum_univ_succ, uniform3, canonicalK0, canonicalK1,
    Matrix.mul_apply, edgeEntropy]
  rw [h1, h2]
  ring

/-- A rigorous quantitative bound, rather than a floating-point threshold. -/
theorem finiteEPR_canonical_strobe_gt_one_twentieth :
    (1 / 20 : ℝ) < finiteEPR uniform3 (canonicalK0 * canonicalK1) := by
  rw [finiteEPR_canonical_strobe_formula]
  have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2905 / 1933)
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1447 / 475)
  norm_num at h1 h2
  linarith

theorem two_state_symmetric_commute (a b : ℝ) :
    (!![a, 1-a; 1-a, a] : Matrix (Fin 2) (Fin 2) ℝ) * !![b, 1-b; 1-b, b] =
    !![b, 1-b; 1-b, b] * !![a, 1-a; 1-a, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem two_state_doubly_stochastic_shape (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) :
    P = !![P 0 0, 1 - P 0 0; 1 - P 0 0, P 0 0] := by
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hc0 := hcol 0
  norm_num [Fin.sum_univ_succ] at hr0 hr1 hc0
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem two_state_doubly_stochastic_commute (P Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hPr : ∀ i, ∑ j, P i j = 1) (hPc : ∀ j, ∑ i, P i j = 1)
    (hQr : ∀ i, ∑ j, Q i j = 1) (hQc : ∀ j, ∑ i, Q i j = 1) : P * Q = Q * P := by
  have hP := two_state_doubly_stochastic_shape P hPr hPc
  have hQ := two_state_doubly_stochastic_shape Q hQr hQc
  conv_lhs => rw [hP, hQ]
  conv_rhs => rw [hQ, hP]
  exact two_state_symmetric_commute _ _

/-- Finite three-cycle clock, with the same orientation as the Python code. -/
def cycleClock (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r, p, q; q, r, p; p, q, r]

theorem stochastic_cycleClock (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hsum : p + q + r = 1) : stochastic (cycleClock p q r) := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simpa [cycleClock] using (by assumption : _)
  · intro i; fin_cases i <;> simp [cycleClock, Fin.sum_univ_succ] <;> linarith

theorem stationary_cycleClock (p q r : ℝ) (hsum : p + q + r = 1) :
    stationary uniform3 (cycleClock p q r) := by
  intro i; fin_cases i <;> simp [uniform3, cycleClock, Fin.sum_univ_succ] <;> linarith

theorem finiteEPR_cycleClock (p q r : ℝ) :
    finiteEPR uniform3 (cycleClock p q r) = edgeEntropy p q + edgeEntropy q p := by
  have he (a b : ℝ) : edgeEntropy ((1 / 3) * a) ((1 / 3) * b) =
      (1 / 3) * edgeEntropy a b := edgeEntropy_scale _ _ _
  norm_num [finiteEPR, Fin.sum_univ_succ, uniform3, cycleClock, he]
  ring

theorem finiteEPR_cycleClock_formula (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) :
    finiteEPR uniform3 (cycleClock p q r) = (p - q) * Real.log (p / q) := by
  rw [finiteEPR_cycleClock]
  simp only [edgeEntropy, hp.ne', hq.ne', if_false]
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
  ring

theorem finiteEPR_biasedClock (β b : ℝ) (hβ : 0 < β) (hb : 0 ≤ b) (hb' : b < 1) :
    finiteEPR uniform3 (cycleClock (β * (1 + b) / 2) (β * (1 - b) / 2) (1 - β)) =
    β * b * Real.log ((1 + b) / (1 - b)) := by
  have hp : 0 < β * (1 + b) / 2 := by positivity
  have hbm : 0 < 1 - b := sub_pos.mpr hb'
  have hq : 0 < β * (1 - b) / 2 := by positivity
  rw [finiteEPR_cycleClock_formula _ _ _ hp hq]
  congr 1
  · ring
  · congr 1
    field_simp

theorem finiteEPR_biasedClock_pos (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) (hb' : b < 1) :
    0 < finiteEPR uniform3
      (cycleClock (β * (1 + b) / 2) (β * (1 - b) / 2) (1 - β)) := by
  rw [finiteEPR_biasedClock β b hβ hb.le hb']
  have hbm : 0 < 1 - b := sub_pos.mpr hb'
  have hratio : 1 < (1 + b) / (1 - b) := by
    apply (lt_div_iff₀ hbm).mpr
    linarith
  exact mul_pos (mul_pos hβ hb) (Real.log_pos hratio)

def canonicalFamily (φ : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if φ = 1 then canonicalK1 else canonicalK0

theorem stochastic_canonicalFamily : ∀ φ, stochastic (canonicalFamily φ) := by
  intro φ
  by_cases h : φ = 1
  · simpa [canonicalFamily, h] using stochastic_canonicalK1
  · simpa [canonicalFamily, h] using stochastic_canonicalK0

theorem detailedBalance_canonicalFamily : ∀ φ, detailedBalance uniform3 (canonicalFamily φ) := by
  intro φ
  by_cases h : φ = 1
  · simpa [canonicalFamily, h] using detailedBalance_canonicalK1
  · simpa [canonicalFamily, h] using detailedBalance_canonicalK0

theorem detailedBalance_unbiasedClock (p r : ℝ) :
    detailedBalance uniform3 (cycleClock p p r) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [uniform3, cycleClock]

theorem reciprocalSupport_cycleClock (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) :
    reciprocalSupport uniform3 (cycleClock p q r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [uniform3, cycleClock, hp.ne', hq.ne']

/-- The exact null example keeps the noncommuting family and has zero audits
    for every horizon, including both coupling endpoints. -/
theorem canonical_null (α β : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    let S := cycleClock (β / 2) (β / 2) (1 - β)
    stochastic (lifted α S canonicalFamily) ∧
    probability (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2) ∧
    stationary (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) ∧
    reciprocalSupport (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) ∧
    finiteEPR (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) = 0 ∧
    (∀ T, finitePathKL (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) T = 0) ∧
    canonicalK0 * canonicalK1 ≠ canonicalK1 * canonicalK0 := by
  have hS := stochastic_cycleClock (β / 2) (β / 2) (1 - β)
    (by positivity) (by positivity) (sub_nonneg.mpr hβ') (by ring)
  obtain ⟨a, b, c, d, e, f⟩ := protocol_trap_entropy α hα hα'
    _ canonicalFamily uniform3 uniform3 probability_uniform3 probability_uniform3
    hS stochastic_canonicalFamily (detailedBalance_unbiasedClock _ _) detailedBalance_canonicalFamily
  exact ⟨a, b, c, d, e, f, canonical_noncommuting⟩

/-- The driven example includes all finite-KL hypotheses rather than assuming
    the stationarity or support of the lifted chain. -/
theorem canonical_driven (α β b : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hb : 0 ≤ b) (hb' : b < 1) :
    let S := cycleClock (β * (1 + b) / 2) (β * (1 - b) / 2) (1 - β)
    stochastic (lifted α S canonicalFamily) ∧
    probability (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2) ∧
    stationary (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) ∧
    reciprocalSupport (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) ∧
    finiteEPR (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α S canonicalFamily) = α * β * b * Real.log ((1 + b) / (1 - b)) := by
  have hbm : 0 < 1 - b := sub_pos.mpr hb'
  have hp : 0 < β * (1 + b) / 2 := by positivity
  have hq : 0 < β * (1 - b) / 2 := by positivity
  have hsum : β * (1 + b) / 2 + β * (1 - b) / 2 + (1 - β) = 1 := by ring
  obtain ⟨a, c, d, e, f⟩ := clock_audit α hα hα' _ canonicalFamily uniform3 uniform3
    probability_uniform3 probability_uniform3
    (stochastic_cycleClock _ _ _ hp.le hq.le (sub_nonneg.mpr hβ') hsum)
    stochastic_canonicalFamily (stationary_cycleClock _ _ _ hsum)
    (reciprocalSupport_cycleClock _ _ _ hp hq) detailedBalance_canonicalFamily
  refine ⟨a, c, d, e, ?_⟩
  rw [f, finiteEPR_biasedClock β b hβ hb hb']
  ring

theorem canonical_driven_pos (α β b : ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hb : 0 < b) (hb' : b < 1) :
    0 < finiteEPR (fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2)
      (lifted α (cycleClock (β * (1 + b) / 2) (β * (1 - b) / 2) (1 - β)) canonicalFamily) := by
  have he := (canonical_driven α β b hα.le hα' hβ hβ' hb.le hb').2.2.2.2
  rw [he]
  have hbm : 0 < 1 - b := sub_pos.mpr hb'
  have hratio : 1 < (1 + b) / (1 - b) := by
    apply (lt_div_iff₀ hbm).mpr
    linarith
  exact mul_pos (mul_pos (mul_pos hα hβ) hb) (Real.log_pos hratio)

end
end SixBirds
