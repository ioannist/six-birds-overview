import GeneratorCurrency.General.Cayley
import Mathlib.Tactic

namespace GeneratorCurrency

/-- The formal multivariate polynomial for `xᵀSx/2`. -/
noncomputable def quadraticPolynomial {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) : MvPolynomial n ℚ :=
  ∑ i, ∑ j, MvPolynomial.C (S i j / 2) *
    MvPolynomial.X i * MvPolynomial.X j

/-- The formal gradient of a symmetric quadratic is `Sx`. -/
theorem quadraticPolynomial_gradient {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S)
    (x : n → ℚ) (k : n) :
    formalGradient (quadraticPolynomial S) x k = S.mulVec x k := by
  classical
  simp [formalGradient, quadraticPolynomial, Matrix.mulVec, Pi.single_apply]
  simp_rw [apply_ite]
  simp [MvPolynomial.eval_mul, Finset.sum_add_distrib]
  let a : n → ℚ := fun i => S i k / 2 * x i
  let b : n → ℚ := fun i => ∑ j, x j * (S i j / 2)
  change (∑ i, if i = k then a i + b i else a i) =
    ∑ j, S k j * x j
  have hterm (i : n) : (if i = k then a i + b i else a i) =
      a i + if i = k then b i else 0 := by
    split_ifs <;> simp
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsym (i : n) : S i k = S k i := by
    have h := congrFun (congrFun hS k) i
    simpa using h
  simp only [a, b]
  simp_rw [hsym]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The polynomial representation evaluates to the declared quadratic storage. -/
theorem quadraticPolynomial_eval {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (x : n → ℚ) :
    MvPolynomial.eval x (quadraticPolynomial S) = quadraticStorage S x := by
  classical
  simp [quadraticPolynomial, quadraticStorage, Matrix.mulVec,
    dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- D3-T2.1: the formal algebraic derivative of Hamiltonian quadratic
storage vanishes at every rational state. -/
theorem T2_1_formal_derivative {n : Type*} [Fintype n] [DecidableEq n]
    (D : HamiltonianData n) (x : n → ℚ) :
    algebraicDerivative D.generator (quadraticPolynomial D.S) x = 0 := by
  unfold algebraicDerivative directionalDerivative
  have hg : formalGradient (quadraticPolynomial D.S) x = D.S.mulVec x := by
    funext i
    exact quadraticPolynomial_gradient D.S D.symmetric x i
  rw [hg]
  exact T2_1_pair_zero D.S D.generator D.symmetric
    (T2_1_generator_identity D.S D.J D.symmetric D.skew) x

end GeneratorCurrency

namespace GeneratorCurrency

/-- Degree-at-most-two quadratic-plus-linear storage polynomial. -/
noncomputable def affineQuadraticPolynomial {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (b : n → ℚ) (c : ℚ) : MvPolynomial n ℚ :=
  quadraticPolynomial S +
    (∑ i, MvPolynomial.C (b i) * MvPolynomial.X i) +
    MvPolynomial.C c

/-- The formal gradient of symmetric quadratic-plus-linear storage is `Sx+b`. -/
theorem affineQuadratic_gradient {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S)
    (b : n → ℚ) (c : ℚ) (x : n → ℚ) (k : n) :
    formalGradient (affineQuadraticPolynomial S b c) x k =
      S.mulVec x k + b k := by
  classical
  simp [formalGradient, affineQuadraticPolynomial, Pi.single_apply]
  exact quadraticPolynomial_gradient S hS x k


/-- D3-T4.1, degree at most two: equal formal gradients of symmetric
quadratic-plus-linear storages force equality of all nonconstant coefficients;
the evaluated storages differ by their constant terms. -/
theorem T4_1_equal_gradients_constant {n : Type*} [Fintype n] [DecidableEq n]
    (S T : Matrix n n ℚ) (hS : S.transpose = S) (hT : T.transpose = T)
    (b d : n → ℚ) (c e : ℚ)
    (hgrad : ∀ x i, formalGradient (affineQuadraticPolynomial S b c) x i =
      formalGradient (affineQuadraticPolynomial T d e) x i) :
    S = T ∧ b = d ∧
      ∀ x, MvPolynomial.eval x (affineQuadraticPolynomial S b c) -
        MvPolynomial.eval x (affineQuadraticPolynomial T d e) = c - e := by
  have hb : b = d := by
    funext i
    have h := hgrad 0 i
    rw [affineQuadratic_gradient S hS, affineQuadratic_gradient T hT] at h
    simpa using h
  have hST : S = T := by
    ext i j
    have h := hgrad (Pi.single j 1) i
    rw [affineQuadratic_gradient S hS,
      affineQuadratic_gradient T hT, ← hb] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  refine ⟨hST, hb, ?_⟩
  intro x
  subst T
  subst d
  simp [affineQuadraticPolynomial]


/-- D3-T3.1: the open balance uses the genuine formal polynomial gradient. -/
theorem T3_1_formal_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (x : n → ℚ) (u : m → ℚ) :
    directionalDerivative (quadraticPolynomial D.S) x
      (D.generator.mulVec x + D.B.mulVec u) =
      dotProduct (D.B.transpose.mulVec (D.S.mulVec x)) u := by
  unfold directionalDerivative
  have hg : formalGradient (quadraticPolynomial D.S) x = D.S.mulVec x := by
    funext i
    exact quadraticPolynomial_gradient D.S D.symmetric x i
  rw [hg]
  exact T3_1_algebraic_balance D x u

end GeneratorCurrency
