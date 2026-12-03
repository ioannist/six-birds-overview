import GeneratorCurrency.Witnesses.Algebra

namespace GeneratorCurrency.Witnesses

def oscJ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
def oscB : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

def oscillator : OpenSystem (Fin 2) (Fin 1) where
  S := unit2
  J := oscJ
  symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  skew := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  B := oscB

/-- W-D3-8: the oscillator has generator `J` and output `x₁`. -/
theorem W_D3_8_generator : oscillator.generator = oscJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oscillator, HamiltonianData.generator, oscJ, unit2,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem W_D3_8_storage (x : Fin 2 → ℚ) :
    quadraticStorage oscillator.S x = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
  simp [quadraticStorage, oscillator, unit2, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

theorem W_D3_8_output (x : Fin 2 → ℚ) :
    (oscillator.B.transpose.mulVec (oscillator.S.mulVec x)) 0 = x 0 := by
  simp [oscillator, oscB, unit2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- W-D3-8: the quadratic storage as a genuine multivariate polynomial. -/
noncomputable def oscillatorPolynomial : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2 +
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 ^ 2

/-- W-D3-8: its formal gradient is the state vector. -/
theorem W_D3_8_gradient (x : Fin 2 → ℚ) (i : Fin 2) :
    formalGradient oscillatorPolynomial x i = x i := by
  fin_cases i <;>
    simp [formalGradient, oscillatorPolynomial, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X] <;> ring

/-- W-D3-8: the gradient pairing is exactly the polynomial `x₁ u`. -/
theorem W_D3_8_open_balance (x : Fin 2 → ℚ) (u : Fin 1 → ℚ) :
    dotProduct (oscillator.S.mulVec x)
      (oscillator.generator.mulVec x + oscillator.B.mulVec u) = x 0 * u 0 := by
  rw [W_D3_8_generator]
  simp [oscillator, oscJ, oscB, unit2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- W-D3-8: `D_(Ax+Bu) H = x₁u` uses the formal polynomial gradient. -/
theorem W_D3_8_formal_open_balance (x : Fin 2 → ℚ) (u : Fin 1 → ℚ) :
    directionalDerivative oscillatorPolynomial x
      (oscillator.generator.mulVec x + oscillator.B.mulVec u) = x 0 * u 0 := by
  unfold directionalDerivative
  have hg : formalGradient oscillatorPolynomial x = oscillator.S.mulVec x := by
    funext i
    rw [W_D3_8_gradient]
    fin_cases i <;>
      simp [oscillator, unit2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [hg]
  exact W_D3_8_open_balance x u

/-- W-D3-8: two matched ports with `u₁=-y₂`, `u₂=y₁` cancel. -/
theorem W_D3_8_ports_cancel (y₁ y₂ : ℚ) :
    y₁ * (-y₂) + y₂ * y₁ = 0 := by ring

/-- W-D3-8: the Cayley denominator of the oscillator is nonsingular. -/
theorem W_D3_8_cayley_invertible :
    (cayleyDenominator oscJ).det ≠ 0 := by
  norm_num [cayleyDenominator, oscJ, Matrix.det_fin_two]

def oscillatorCayley : CayleyStep (Fin 2) :=
  ⟨oscJ, W_D3_8_cayley_invertible⟩

/-- W-D3-8: the exact rational Cayley step is a rotation with 3/5, 4/5 entries. -/
theorem W_D3_8_cayley_matrix :
    oscillatorCayley.matrix = !![(3/5 : ℚ), 4/5; -4/5, 3/5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oscillatorCayley, CayleyStep.matrix, cayleyDenominator,
      oscJ, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- W-D3-8: the Cayley step preserves the oscillator quadratic form. -/
theorem W_D3_8_cayley_isometry :
    oscillatorCayley.matrix.transpose * unit2 * oscillatorCayley.matrix = unit2 := by
  rw [W_D3_8_cayley_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unit2, Matrix.mul_apply, Fin.sum_univ_succ]

/-- W-D3-8: every oscillator midpoint step has exact supply balance. -/
theorem W_D3_8_midpoint_balance (s : MidpointStep oscillator) :
    quadraticStorage oscillator.S s.after - quadraticStorage oscillator.S s.before =
      s.supply := by
  have h0 := congrArg (fun v : Fin 2 → ℚ => v 0) s.equation
  have h1 := congrArg (fun v : Fin 2 → ℚ => v 1) s.equation
  rw [W_D3_8_generator] at h0 h1
  simp [MidpointStep.supply, MidpointStep.output, MidpointStep.midpoint,
    quadraticStorage, oscillator, oscJ, oscB, unit2, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ] at h0 h1 ⊢
  change s.after 0 = s.before 0 + (s.before 1 + s.after 1) / 2 + s.input 0 at h0
  change s.after 1 = s.before 1 + -((s.before 0 + s.after 0) / 2) at h1
  linear_combination (s.before 0 + s.after 0) / 2 * h0 +
    (s.before 1 + s.after 1) / 2 * h1

/-- W-D3-8: five adjoining midpoint steps telescope exactly. -/
theorem W_D3_8_five_step_ledger
    (s₀ s₁ s₂ s₃ s₄ : MidpointStep oscillator)
    (h₀ : s₀.after = s₁.before) (h₁ : s₁.after = s₂.before)
    (h₂ : s₂.after = s₃.before) (h₃ : s₃.after = s₄.before) :
    quadraticStorage oscillator.S s₄.after - quadraticStorage oscillator.S s₀.before =
      ledgerBalance [s₀, s₁, s₂, s₃, s₄] := by
  have b₀ := W_D3_8_midpoint_balance s₀
  have b₁ := W_D3_8_midpoint_balance s₁
  have b₂ := W_D3_8_midpoint_balance s₂
  have b₃ := W_D3_8_midpoint_balance s₃
  have b₄ := W_D3_8_midpoint_balance s₄
  simp [ledgerBalance]
  rw [← h₀] at b₁
  rw [← h₁] at b₂
  rw [← h₂] at b₃
  rw [← h₃] at b₄
  linarith

/-! The oracle's explicit five-step run. All states and inputs are rational
closed forms, and each step carries its midpoint-equation proof. -/

def oracleX₀ : Fin 2 → ℚ := ![1, 0]
def oracleX₁ : Fin 2 → ℚ := ![1, -1]
def oracleX₂ : Fin 2 → ℚ := ![-1, -1]
def oracleX₃ : Fin 2 → ℚ := ![1 / 5, -3 / 5]
def oracleX₄ : Fin 2 → ℚ := ![-9 / 25, -13 / 25]
def oracleX₅ : Fin 2 → ℚ := ![-137 / 375, -59 / 375]

def oracleU₀ : Fin 1 → ℚ := ![1 / 2]
def oracleU₁ : Fin 1 → ℚ := ![-1]
def oracleU₂ : Fin 1 → ℚ := ![2]
def oracleU₃ : Fin 1 → ℚ := ![0]
def oracleU₄ : Fin 1 → ℚ := ![1 / 3]

/-- W-D3-8: the first oracle step is an actual midpoint step. -/
def oracleStep₀ : MidpointStep oscillator where
  before := oracleX₀
  after := oracleX₁
  input := oracleU₀
  equation := by
    rw [W_D3_8_generator]
    funext i
    fin_cases i <;>
      norm_num [oracleX₀, oracleX₁, oracleU₀, oscillator, oscJ, oscB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def oracleStep₁ : MidpointStep oscillator where
  before := oracleX₁
  after := oracleX₂
  input := oracleU₁
  equation := by
    rw [W_D3_8_generator]
    funext i
    fin_cases i <;>
      norm_num [oracleX₁, oracleX₂, oracleU₁, oscillator, oscJ, oscB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def oracleStep₂ : MidpointStep oscillator where
  before := oracleX₂
  after := oracleX₃
  input := oracleU₂
  equation := by
    rw [W_D3_8_generator]
    funext i
    fin_cases i <;>
      norm_num [oracleX₂, oracleX₃, oracleU₂, oscillator, oscJ, oscB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def oracleStep₃ : MidpointStep oscillator where
  before := oracleX₃
  after := oracleX₄
  input := oracleU₃
  equation := by
    rw [W_D3_8_generator]
    funext i
    fin_cases i <;>
      norm_num [oracleX₃, oracleX₄, oracleU₃, oscillator, oscJ, oscB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def oracleStep₄ : MidpointStep oscillator where
  before := oracleX₄
  after := oracleX₅
  input := oracleU₄
  equation := by
    rw [W_D3_8_generator]
    funext i
    fin_cases i <;>
      norm_num [oracleX₄, oracleX₅, oracleU₄, oscillator, oscJ, oscB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- W-D3-8: the five concrete supplies, in temporal order. -/
theorem W_D3_8_oracle_supplies :
    oracleStep₀.supply = 1 / 2 ∧
    oracleStep₁.supply = 0 ∧
    oracleStep₂.supply = -(4 / 5) ∧
    oracleStep₃.supply = 0 ∧
    oracleStep₄.supply = -(136 / 1125) := by
  simp [MidpointStep.supply, MidpointStep.output, MidpointStep.midpoint,
    oracleStep₀, oracleStep₁, oracleStep₂, oracleStep₃, oracleStep₄,
    oracleX₀, oracleX₁, oracleX₂, oracleX₃, oracleX₄, oracleX₅,
    oracleU₀, oracleU₁, oracleU₂, oracleU₃, oracleU₄,
    oscillator, oscB, unit2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

/-- W-D3-8: the supplied midpoint steps form an adjoining five-step run. -/
theorem W_D3_8_oracle_telescope :
    quadraticStorage oscillator.S oracleX₅ - quadraticStorage oscillator.S oracleX₀ =
      ledgerBalance [oracleStep₀, oracleStep₁, oracleStep₂, oracleStep₃, oracleStep₄] := by
  exact W_D3_8_five_step_ledger oracleStep₀ oracleStep₁ oracleStep₂
    oracleStep₃ oracleStep₄ (by rfl) (by rfl) (by rfl) (by rfl)

theorem W_D3_8_oracle_storage_values :
    quadraticStorage oscillator.S oracleX₀ = 1 / 2 ∧
    quadraticStorage oscillator.S oracleX₅ = 89 / 1125 := by
  constructor <;> rw [W_D3_8_storage] <;>
    norm_num [oracleX₀, oracleX₅]

/-- W-D3-8: the actual run has a nonzero rational storage change equal to
the explicit sum of its five supplies. -/
theorem W_D3_8_oracle_five_step_value :
    quadraticStorage oscillator.S oracleX₅ - quadraticStorage oscillator.S oracleX₀ =
      (1 / 2 : ℚ) + 0 - 4 / 5 + 0 - 136 / 1125 ∧
    ledgerBalance [oracleStep₀, oracleStep₁, oracleStep₂, oracleStep₃, oracleStep₄] =
      -(947 / 2250 : ℚ) ∧
    quadraticStorage oscillator.S oracleX₅ - quadraticStorage oscillator.S oracleX₀ =
      -(947 / 2250 : ℚ) ∧
    (-(947 / 2250 : ℚ)) ≠ 0 := by
  have ht := W_D3_8_oracle_telescope
  rcases W_D3_8_oracle_supplies with ⟨h₀, h₁, h₂, h₃, h₄⟩
  have hb : ledgerBalance [oracleStep₀, oracleStep₁, oracleStep₂, oracleStep₃,
      oracleStep₄] = -(947 / 2250 : ℚ) := by
    simp [ledgerBalance, h₀, h₁, h₂, h₃, h₄]
    norm_num
  exact ⟨by rw [ht, hb]; norm_num, hb, by rw [ht, hb], by norm_num⟩

end GeneratorCurrency.Witnesses
