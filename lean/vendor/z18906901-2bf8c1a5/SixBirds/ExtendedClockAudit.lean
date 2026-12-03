import SixBirds.ExtendedEntropy

open Matrix Finset
open scoped ENNReal

namespace SixBirds

noncomputable section

theorem extendedEPR_zero_of_detailedBalance {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hdb : detailedBalance μ P) :
    extendedEPR μ P = 0 := by
  rw [extendedEPR_eq_ofReal μ P (reciprocalSupport_of_detailedBalance μ P hdb),
    finiteEPR_zero_of_detailedBalance μ P hdb]
  simp

/-- An active clock component retains every one-way clock flux on any state
    with nonzero probability. Shared self-loops cause no obstruction. -/
theorem reciprocalSupport_clock_of_lifted {X Φ : Type} [Fintype X]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : α ≠ 0) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π)
    (hr : reciprocalSupport (fun z : X × Φ => π z.1 * s z.2) (lifted α S K)) :
    reciprocalSupport s S := by
  have hex : ∃ x, π x ≠ 0 := by
    by_contra h
    push_neg at h
    have hz : (∑ x, π x) = 0 := by simp [h]
    rw [hπ.2] at hz
    norm_num at hz
  obtain ⟨x, hx⟩ := hex
  intro φ ψ
  by_cases hψ : ψ = φ
  · subst ψ; rfl
  have hψ' := Ne.symm hψ
  have he := hr (x, φ) (x, ψ)
  simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pphase, Pstate,
    if_true, hψ, hψ', if_false, mul_zero, add_zero, mul_eq_zero,
    hx, hα, false_or] at he
  simpa only [mul_eq_zero] using he

/-- Clock-only entropy production in extended reals. At alpha = 0, the clock
    contribution is zero even if its entropy production is infinite. -/
theorem extendedEPR_lifted_clock_only {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : 0 ≤ α) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π)
    (hKr : ∀ φ, detailedBalance π (K φ)) :
    extendedEPR (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) =
      ENNReal.ofReal α * extendedEPR s S := by
  by_cases ha0 : α = 0
  · subst α
    have hdb : detailedBalance (fun z : X × Φ => π z.1 * s z.2) (lifted 0 S K) := by
      simpa [lifted] using detailedBalance_Pstate K π s hKr
    rw [extendedEPR_zero_of_detailedBalance _ _ hdb]
    simp
  by_cases hs : reciprocalSupport s S
  · rw [extendedEPR_eq_ofReal _ _
      (reciprocalSupport_lifted α S K π s hs
        (fun φ => reciprocalSupport_of_detailedBalance π (K φ) (hKr φ))),
      extendedEPR_eq_ofReal s S hs, finiteEPR_lifted_clock_only α S K π s hπ hKr,
      ENNReal.ofReal_mul hα]
  · have hl : ¬ reciprocalSupport (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) :=
      fun h => hs (reciprocalSupport_clock_of_lifted α ha0 S K π s hπ h)
    rw [extendedEPR_eq_top_of_nonreciprocal _ _ hl,
      extendedEPR_eq_top_of_nonreciprocal s S hs]
    have ha : ENNReal.ofReal α ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le.mpr (lt_of_le_of_ne hα (Ne.symm ha0))
    simp [ha]

/-- Full driven-clock audit, including normalized Markov data and all horizons,
    without a reciprocal-support assumption on the clock. -/
theorem extended_clock_path_audit {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π) (hs : probability s)
    (hS : stochastic S) (hK : ∀ φ, stochastic (K φ))
    (hstat : stationary s S) (hKr : ∀ φ, detailedBalance π (K φ)) :
    let μ := fun z : X × Φ => π z.1 * s z.2
    let P := lifted α S K
    stochastic P ∧ probability μ ∧ stationary μ P ∧
    extendedEPR μ P = ENNReal.ofReal α * extendedEPR s S ∧
    ∀ T, extendedPathKL μ P T = (T : ℝ≥0∞) * ENNReal.ofReal α * extendedEPR s S := by
  have hP := stochastic_lifted α hα hα' S K hS hK
  have hμ := probability_product π s hπ hs
  have hμP := stationary_product_lifted α S K π s hstat
    (fun φ => stationary_of_detailedBalance π (K φ) (hK φ) (hKr φ))
  have he := extendedEPR_lifted_clock_only α hα S K π s hπ hKr
  refine ⟨hP, hμ, hμP, he, ?_⟩
  intro T
  rw [extendedPathKL_eq_mul_extendedEPR _ _ hμ hP hμP, he, mul_assoc]

end
end SixBirds
