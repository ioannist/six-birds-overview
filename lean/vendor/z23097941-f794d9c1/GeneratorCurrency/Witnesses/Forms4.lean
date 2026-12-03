import GeneratorCurrency.Witnesses.Forms

namespace GeneratorCurrency.Witnesses

def osc4 (w : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, w; 0, 0, -w, 0]

def formNonres (a b : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, 0, 0, 0; 0, a, 0, 0; 0, 0, b, 0; 0, 0, 0, b]

def formRes (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, 0, c, d; 0, a, -d, c; c, -d, b, 0; d, c, 0, b]

private theorem nonres_shape (S : Matrix (Fin 4) (Fin 4) ℚ)
    (h : S ∈ conservedForms (osc4 2)) :
    S = formNonres (S 0 0) (S 2 2) := by
  have hs := h.1
  have hc := h.2
  have c00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) hc
  have c01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 1) hc
  have c02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) hc
  have c03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 3) hc
  have c10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 0) hc
  have c11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 1) hc
  have c12 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 2) hc
  have c13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 3) hc
  have c20 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 0) hc
  have c21 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 1) hc
  have c22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 2) hc
  have c23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 3) hc
  have c30 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 0) hc
  have c31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 1) hc
  have c32 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 2) hc
  have c33 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 3) hc
  have s01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 1) hs
  have s02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) hs
  have s03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 3) hs
  have s12 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 2) hs
  have s13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 3) hs
  have s23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 3) hs
  simp [osc4, Matrix.mul_apply, Fin.sum_univ_succ] at c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33
  simp at s01 s02 s03 s12 s13 s23
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formNonres] <;> linarith

private theorem res_shape (S : Matrix (Fin 4) (Fin 4) ℚ)
    (h : S ∈ conservedForms (osc4 1)) :
    S = formRes (S 0 0) (S 2 2) (S 0 2) (S 0 3) := by
  have hs := h.1
  have hc := h.2
  have c00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) hc
  have c01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 1) hc
  have c02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) hc
  have c03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 3) hc
  have c10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 0) hc
  have c11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 1) hc
  have c12 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 2) hc
  have c13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 3) hc
  have c20 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 0) hc
  have c21 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 1) hc
  have c22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 2) hc
  have c23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 3) hc
  have c30 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 0) hc
  have c31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 1) hc
  have c32 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 2) hc
  have c33 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 3) hc
  have s01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 1) hs
  have s02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) hs
  have s03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 3) hs
  have s12 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 2) hs
  have s13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 1 3) hs
  have s23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 2 3) hs
  simp [osc4, Matrix.mul_apply, Fin.sum_univ_succ] at c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33
  simp at s01 s02 s03 s12 s13 s23
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formRes] <;> linarith

private theorem formNonres_mem (a b : ℚ) :
    formNonres a b ∈ conservedForms (osc4 2) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [formNonres, osc4, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem formRes_mem (a b c d : ℚ) :
    formRes a b c d ∈ conservedForms (osc4 1) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [formRes, osc4, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private def nonresCoords : conservedForms (osc4 2) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun S := ![S.val 0 0, S.val 2 2]
  map_add' := by intro S T; funext i; fin_cases i <;> rfl
  map_smul' := by intro c S; funext i; fin_cases i <;> rfl

private theorem nonresCoords_bijective : Function.Bijective nonresCoords := by
  constructor
  · intro S T h
    apply Subtype.ext
    have h0 : S.val 0 0 = T.val 0 0 := by
      simpa [nonresCoords] using congrArg (fun f : Fin 2 → ℚ => f 0) h
    have h1 : S.val 2 2 = T.val 2 2 := by
      simpa [nonresCoords] using congrArg (fun f : Fin 2 → ℚ => f 1) h
    rw [nonres_shape S.val S.property, nonres_shape T.val T.property, h0, h1]
  · intro v
    refine ⟨⟨formNonres (v 0) (v 1), formNonres_mem _ _⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- W-D3-5: the nonresonant pair `J ⊕ 2J` has two quadratic charges. -/
theorem W_D3_5_nonresonant_dimension :
    Module.finrank ℚ (conservedForms (osc4 2)) = 2 := by
  let e := LinearEquiv.ofBijective nonresCoords nonresCoords_bijective
  rw [LinearEquiv.finrank_eq e]
  simp

private def resCoords : conservedForms (osc4 1) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun S := ![S.val 0 0, S.val 2 2, S.val 0 2, S.val 0 3]
  map_add' := by intro S T; funext i; fin_cases i <;> rfl
  map_smul' := by intro c S; funext i; fin_cases i <;> rfl

private theorem resCoords_bijective : Function.Bijective resCoords := by
  constructor
  · intro S T h
    apply Subtype.ext
    have h0 : S.val 0 0 = T.val 0 0 := by
      simpa [resCoords] using congrArg (fun f : Fin 4 → ℚ => f 0) h
    have h1 : S.val 2 2 = T.val 2 2 := by
      simpa [resCoords] using congrArg (fun f : Fin 4 → ℚ => f 1) h
    have h2 : S.val 0 2 = T.val 0 2 := by
      simpa [resCoords] using congrArg (fun f : Fin 4 → ℚ => f 2) h
    have h3 : S.val 0 3 = T.val 0 3 := by
      simpa [resCoords] using congrArg (fun f : Fin 4 → ℚ => f 3) h
    rw [res_shape S.val S.property, res_shape T.val T.property, h0, h1, h2, h3]
  · intro v
    refine ⟨⟨formRes (v 0) (v 1) (v 2) (v 3), formRes_mem _ _ _ _⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- W-D3-5: the resonant pair `J ⊕ J` has four quadratic charges. -/
theorem W_D3_5_resonant_dimension :
    Module.finrank ℚ (conservedForms (osc4 1)) = 4 := by
  let e := LinearEquiv.ofBijective resCoords resCoords_bijective
  rw [LinearEquiv.finrank_eq e]
  simp

end GeneratorCurrency.Witnesses
