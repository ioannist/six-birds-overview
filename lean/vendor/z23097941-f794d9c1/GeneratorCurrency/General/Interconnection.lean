import GeneratorCurrency.General.Generators
import Mathlib.Tactic

namespace GeneratorCurrency

/-- D3-T3.3: skew interconnection survives the `B K Bᵀ` lift. -/
theorem T3_3_lift_skew {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (J : Matrix n n ℚ)
    (B : Matrix n m ℚ) (K : Matrix m m ℚ)
    (hJ : IsSkew J) (hK : IsSkew K) :
    IsSkew (J + B * K * B.transpose) := by
  unfold IsSkew at *
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.transpose_transpose, hJ, hK]
  simp [Matrix.mul_assoc, add_comm]

/-- D3-T3.3: feedback by skew `K` remains Hamiltonian and conserves `S`. -/
theorem T3_3_closed_identity {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (S J : Matrix n n ℚ)
    (B : Matrix n m ℚ) (K : Matrix m m ℚ)
    (hS : S.transpose = S) (hJ : IsSkew J) (hK : IsSkew K) :
    ((J + B * K * B.transpose) * S).transpose * S +
      S * ((J + B * K * B.transpose) * S) = 0 :=
  T2_1_generator_identity S (J + B * K * B.transpose)
    hS (T3_3_lift_skew J B K hJ hK)

end GeneratorCurrency

namespace GeneratorCurrency

private theorem transpose_pair {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℚ) (x y : n → ℚ) :
    dotProduct x (K.mulVec y) = dotProduct (K.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  simpa only [Matrix.transpose_transpose] using
    (Matrix.vecMul_transpose K.transpose x)

/-- D3-T3.3: every skew interconnection has zero internal supply. -/
theorem T3_3_skew_supply {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℚ) (hK : IsSkew K) (y : m → ℚ) :
    dotProduct y (K.mulVec y) = 0 := by
  have h := transpose_pair K y y
  rw [hK] at h
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (K.mulVec y) y] at h
  linarith


/-- D3-T3.3: zero quadratic supply for all vectors characterizes skewness. -/
theorem T3_3_supply_iff_skew {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℚ) :
    (∀ y : m → ℚ, dotProduct y (K.mulVec y) = 0) ↔ IsSkew K := by
  constructor
  · intro h
    unfold IsSkew
    ext i j
    have hi := h (Pi.single i 1)
    have hj := h (Pi.single j 1)
    have hijq := h (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at hijq
    simp [dotProduct, Matrix.mulVec, Pi.single_apply] at hijq hi hj
    change K j i = -(K i j)
    linear_combination hijq - hi - hj
  · intro h y
    exact T3_3_skew_supply K h y

end GeneratorCurrency
