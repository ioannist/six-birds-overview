import SixBirds.ExtendedEntropy
import SixBirds.Canonical

open Matrix Finset

namespace SixBirds

noncomputable section

/-- The manuscript's driven formula, lifted all the way to stationary paths
    at every finite horizon. -/
theorem canonical_driven_path_rate (α β b : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hb : 0 ≤ b) (hb' : b < 1) (T : ℕ) :
    let μ := fun z : Fin 3 × Fin 3 => uniform3 z.1 * uniform3 z.2
    let P := lifted α (cycleClock (β * (1 + b) / 2) (β * (1 - b) / 2) (1 - β)) canonicalFamily
    finitePathKL μ P T = (T : ℝ) * α * β * b * Real.log ((1 + b) / (1 - b)) := by
  obtain ⟨hP, hμ, hstat, hs, he⟩ := canonical_driven α β b hα hα' hβ hβ' hb hb'
  dsimp only
  rw [finitePathKL_eq_mul_finiteEPR _ _ hP hstat hs, he]
  ring

theorem canonical_strobe_path_rate (T : ℕ) :
    finitePathKL uniform3 (canonicalK0 * canonicalK1) T =
      (T : ℝ) * (27 / 625) * (2 * Real.log (2905 / 1933) + Real.log (1447 / 475)) := by
  rw [finitePathKL_eq_mul_finiteEPR _ _ stochastic_canonical_strobe
    stationary_canonical_strobe reciprocalSupport_canonical_strobe,
    finiteEPR_canonical_strobe_formula]
  ring

theorem finitePathKL_zero_iff_detailedBalance {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hstat : stationary μ P) (hs : reciprocalSupport μ P) (T : ℕ) (hT : 0 < T) :
    finitePathKL μ P T = 0 ↔ detailedBalance μ P := by
  rw [finitePathKL_eq_mul_finiteEPR μ P hP hstat hs T, mul_eq_zero]
  have hne : (T : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hT
  simp only [hne, false_or, finiteEPR_eq_zero_iff μ P hμ.1 hP.1 hs]

def oneWayClock : Matrix (Fin 3) (Fin 3) ℝ := cycleClock 1 0 0

theorem stochastic_oneWayClock : stochastic oneWayClock :=
  stochastic_cycleClock _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem stationary_oneWayClock : stationary uniform3 oneWayClock :=
  stationary_cycleClock _ _ _ (by norm_num)

theorem nonreciprocal_oneWayClock : ¬ reciprocalSupport uniform3 oneWayClock := by
  intro h
  have hz := h 0 1
  norm_num [uniform3, oneWayClock, cycleClock] at hz

/-- A genuine infinite-KL instance of the general theorem. -/
theorem oneWayClock_path_infinite (T : ℕ) (hT : 0 < T) :
    extendedPathKL uniform3 oneWayClock T = ⊤ :=
  extendedPathKL_eq_top_of_nonreciprocal uniform3 oneWayClock probability_uniform3
    stochastic_oneWayClock stationary_oneWayClock nonreciprocal_oneWayClock T hT

def absorbingKernel : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 2, 1 / 2]

def absorbingLaw : Fin 2 → ℝ := ![1, 0]

theorem stochastic_absorbingKernel : stochastic absorbingKernel := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [absorbingKernel]
  · intro i; fin_cases i <;> norm_num [absorbingKernel, Fin.sum_univ_succ]

theorem probability_absorbingLaw : probability absorbingLaw := by
  constructor
  · intro i; fin_cases i <;> norm_num [absorbingLaw]
  · norm_num [absorbingLaw, Fin.sum_univ_succ]

theorem detailedBalance_absorbing : detailedBalance absorbingLaw absorbingKernel := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [absorbingLaw, absorbingKernel]

/-- A nontrivial stochastic kernel with a transient state of exactly zero
    stationary mass is covered at every horizon. -/
theorem absorbing_path_zero (T : ℕ) : extendedPathKL absorbingLaw absorbingKernel T = 0 := by
  rw [extendedPathKL_eq_ofReal _ _
    (reciprocalSupport_of_detailedBalance _ _ detailedBalance_absorbing),
    finitePathKL_zero_of_detailedBalance _ _ detailedBalance_absorbing]
  simp

def resetKernel : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

def nonstationaryLaw : Fin 2 → ℝ := ![4 / 5, 1 / 5]

theorem probability_nonstationaryLaw : probability nonstationaryLaw := by
  constructor
  · intro i; fin_cases i <;> norm_num [nonstationaryLaw]
  · norm_num [nonstationaryLaw, Fin.sum_univ_succ]

theorem stochastic_resetKernel : stochastic resetKernel := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [resetKernel]
  · intro i; fin_cases i <;> norm_num [resetKernel, Fin.sum_univ_succ]

theorem reciprocalSupport_reset : reciprocalSupport nonstationaryLaw resetKernel := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [nonstationaryLaw, resetKernel]

theorem reset_law_not_stationary : ¬ stationary nonstationaryLaw resetKernel := by
  intro h
  have hz := h 0
  norm_num [nonstationaryLaw, resetKernel, Fin.sum_univ_succ] at hz

lemma log_one_quarter : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
  rw [one_div, Real.log_inv]

theorem reset_edge_entropy : finiteEPR nonstationaryLaw resetKernel = (3 / 10 : ℝ) * Real.log 4 := by
  norm_num [finiteEPR, nonstationaryLaw, resetKernel, Fin.sum_univ_succ, edgeEntropy]
  rw [log_one_quarter]
  ring

theorem reset_two_step_entropy : finitePathKL nonstationaryLaw resetKernel 2 =
    (3 / 10 : ℝ) * Real.log 4 := by
  have hc2 (x : Fin 2) (xs : Fin 2 → Fin 2) :
      Fin.cons (α := fun _ : Fin 3 => Fin 2) x xs (2 : Fin 3) = xs 1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by decide, Fin.cons_succ]
  norm_num [finitePathKL, sum_fin_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_one, hc2,
    List.ofFn_cons, forwardPathWeight, forwardPathWeight.transitionWeight, backwardPathWeight,
    nonstationaryLaw, resetKernel, edgeEntropy]
  rw [log_one_quarter]
  ring

/-- Deleting stationarity produces an actual false target, not a record-only
    failure: Sigma_2 differs from 2 EPR for valid positive probability laws. -/
theorem path_rate_fails_without_stationarity :
    finitePathKL nonstationaryLaw resetKernel 2 ≠ 2 * finiteEPR nonstationaryLaw resetKernel := by
  rw [reset_two_step_entropy, reset_edge_entropy]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  intro h
  linarith

/-- All other probabilistic hypotheses hold in the stationarity ablation. -/
theorem nonstationary_path_counterexample :
    probability nonstationaryLaw ∧ stochastic resetKernel ∧
    reciprocalSupport nonstationaryLaw resetKernel ∧
    ¬ stationary nonstationaryLaw resetKernel ∧
    finitePathKL nonstationaryLaw resetKernel 2 ≠ 2 * finiteEPR nonstationaryLaw resetKernel :=
  ⟨probability_nonstationaryLaw, stochastic_resetKernel, reciprocalSupport_reset,
    reset_law_not_stationary, path_rate_fails_without_stationarity⟩

end
end SixBirds
