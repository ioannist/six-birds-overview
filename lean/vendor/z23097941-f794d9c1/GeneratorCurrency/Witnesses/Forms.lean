import GeneratorCurrency.Witnesses.Oscillator

namespace GeneratorCurrency.Witnesses

private theorem osc_shape (S : Matrix (Fin 2) (Fin 2) ℚ)
    (h : S ∈ conservedForms oscJ) : S = S 0 0 • unit2 := by
  have hs := h.1
  have hc := h.2
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hc
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hc
  have h01s := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hs
  simp [oscJ, Matrix.mul_apply, Fin.sum_univ_succ] at h01 h00
  simp at h01s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unit2] <;> linarith

private theorem unit2_conserved : unit2 ∈ conservedForms oscJ := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unit2, oscJ, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem osc_forms_span : conservedForms oscJ = ℚ ∙ unit2 := by
  ext S
  constructor
  · intro h
    exact Submodule.mem_span_singleton.mpr ⟨S 0 0, (osc_shape S h).symm⟩
  · intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact (conservedForms oscJ).smul_mem c unit2_conserved

/-- W-D3-5: one oscillator has exactly one independent quadratic charge. -/
theorem W_D3_5_single_dimension : Module.finrank ℚ (conservedForms oscJ) = 1 := by
  rw [osc_forms_span]
  apply finrank_span_singleton
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  norm_num [unit2] at h00

private theorem decay_forms_bot : conservedForms decay2 = ⊥ := by
  apply eq_bot_iff.mpr
  intro S h
  have hc := h.2
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j) hc
  fin_cases i <;> fin_cases j <;>
    norm_num [decay2, Matrix.mul_apply, Fin.sum_univ_succ] at hij ⊢ <;> linarith

/-- W-D3-5: uniform decay has no nonzero conserved quadratic charge. -/
theorem W_D3_5_decay_dimension : Module.finrank ℚ (conservedForms decay2) = 0 := by
  rw [decay_forms_bot]
  simp

end GeneratorCurrency.Witnesses
