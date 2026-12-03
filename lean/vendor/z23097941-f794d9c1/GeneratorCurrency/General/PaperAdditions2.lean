import GeneratorCurrency.General.Quadratic
import GeneratorCurrency.General.Temporal
import GeneratorCurrency.Witnesses.Finite
import Mathlib.Tactic

noncomputable section
namespace GeneratorCurrency

/-- The explicit midpoint solution for arbitrary rational state and input matrices. -/
def midpointSolution {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (x : n → ℚ) (u : m → ℚ) : n → ℚ :=
  (cayleyDenominator A)⁻¹.mulVec
    ((1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u)

private theorem midpoint_linear_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (x y : n → ℚ) (u : m → ℚ) :
    y = x + A.mulVec ((x + y) / 2) + B.mulVec u ↔
      (cayleyDenominator A).mulVec y =
        (1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u := by
  have hm : ((x + y) / 2 : n → ℚ) = (1 / 2 : ℚ) • (x + y) := by
    ext i
    simp [Pi.div_apply, Pi.smul_apply]
    ring
  have hid : (cayleyDenominator A).mulVec y -
      ((1 + (1 / 2 : ℚ) • A).mulVec x + B.mulVec u) =
      y - (x + A.mulVec ((x + y) / 2) + B.mulVec u) := by
    rw [hm]
    ext i
    simp [cayleyDenominator, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [hid]
    exact sub_eq_zero.mpr h
  · intro h
    apply sub_eq_zero.mp
    rw [← hid]
    exact sub_eq_zero.mpr h

/-- Under exactly the denominator determinant receipt, the midpoint equation
is equivalent to equality with its explicit inverse-matrix solution. -/
theorem midpoint_equation_iff_solution {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (hdet : (cayleyDenominator A).det ≠ 0)
    (x y : n → ℚ) (u : m → ℚ) :
    y = x + A.mulVec ((x + y) / 2) + B.mulVec u ↔ y = midpointSolution A B x u := by
  rw [midpoint_linear_iff]
  have hu : IsUnit (cayleyDenominator A).det := isUnit_iff_ne_zero.mpr hdet
  constructor
  · intro h
    have hh := congrArg (fun z => (cayleyDenominator A)⁻¹.mulVec z) h
    dsimp only at hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at hh
    exact hh
  · intro h
    rw [h, midpointSolution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]

/-- Every state and input have exactly one midpoint successor whenever
`det (I - A/2) ≠ 0`; no Hamiltonian or symmetry premise is needed. -/
theorem midpoint_existsUnique {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℚ) (B : Matrix n m ℚ)
    (hdet : (cayleyDenominator A).det ≠ 0) (x : n → ℚ) (u : m → ℚ) :
    _root_.ExistsUnique (fun y : n → ℚ =>
      y = x + A.mulVec ((x + y) / 2) + B.mulVec u) := by
  refine ⟨midpointSolution A B x u,
    (midpoint_equation_iff_solution A B hdet x _ u).mpr rfl, ?_⟩
  intro y hy
  exact (midpoint_equation_iff_solution A B hdet x y u).mp hy

/-- The actual D3 midpoint-step record obtained from the unique solution. -/
def solvedMidpointStep {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (hdet : (cayleyDenominator D.generator).det ≠ 0) (x : n → ℚ) (u : m → ℚ) :
    MidpointStep D where
  before := x
  after := midpointSolution D.generator D.B x u
  input := u
  equation := (midpoint_equation_iff_solution D.generator D.B hdet x _ u).mpr rfl

/-- Every actual D3 midpoint step has the explicit inverse-matrix successor. -/
theorem midpointStep_after_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (hdet : (cayleyDenominator D.generator).det ≠ 0) (s : MidpointStep D) :
    s.after = midpointSolution D.generator D.B s.before s.input :=
  (midpoint_equation_iff_solution D.generator D.B hdet s.before s.after s.input).mp s.equation


/-- For fixed initial state and input, the actual midpoint-step record is unique. -/
theorem midpointStep_existsUnique {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (hdet : (cayleyDenominator D.generator).det ≠ 0) (x : n → ℚ) (u : m → ℚ) :
    _root_.ExistsUnique (fun s : MidpointStep D => s.before = x ∧ s.input = u) := by
  refine ⟨solvedMidpointStep D hdet x u, ⟨rfl,rfl⟩, ?_⟩
  intro s hs
  have ha : s.after = midpointSolution D.generator D.B x u := by
    rw [midpointStep_after_eq D hdet s, hs.1, hs.2]
  cases s with
  | mk before after input equation =>
    change before = x ∧ input = u at hs
    rcases hs with ⟨rfl,rfl⟩
    change after = midpointSolution D.generator D.B before input at ha
    subst after
    rfl

private theorem transpose_pair_paper {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℚ) (x y : n → ℚ) :
    dotProduct x (K.mulVec y) = dotProduct (K.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose K.transpose x)

/-- The actual formal derivative of quadratic storage is its gradient pairing. -/
theorem quadraticDerivative_eq_pair {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) (hS : S.transpose = S) (x : n → ℚ) :
    algebraicDerivative A (quadraticPolynomial S) x =
      dotProduct (S.mulVec x) (A.mulVec x) := by
  unfold algebraicDerivative directionalDerivative
  have hg : formalGradient (quadraticPolynomial S) x = S.mulVec x :=
    funext (quadraticPolynomial_gradient S hS x)
  rw [hg]

/-- Polarization converse for the genuine formal quadratic derivative. -/
theorem quadraticDerivative_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) (hS : S.transpose = S) :
    (∀ x : n → ℚ, algebraicDerivative A (quadraticPolynomial S) x = 0) ↔
      A.transpose * S + S * A = 0 := by
  constructor
  · intro h
    have hk : IsSkew (S * A) := (T3_3_supply_iff_skew (S * A)).mp (by
      intro x
      rw [← Matrix.mulVec_mulVec, transpose_pair_paper, hS]
      rw [← quadraticDerivative_eq_pair A S hS x]
      exact h x)
    unfold IsSkew at hk
    rw [Matrix.transpose_mul, hS] at hk
    rw [hk]
    simp
  · intro h x
    rw [quadraticDerivative_eq_pair A S hS x]
    exact T2_1_pair_zero S A hS h x

private theorem symmetric_quadratic_zero {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℚ) (hK : K.transpose = K)
    (h : ∀ x : n → ℚ, dotProduct x (K.mulVec x) = 0) : K = 0 := by
  have hk := (T3_3_supply_iff_skew K).mp h
  unfold IsSkew at hk
  rw [hK] at hk
  ext i j
  have hij := congrArg (fun M => M i j) hk
  change K i j = -(K i j) at hij
  change K i j = 0
  linarith

/-- Pulling back an evaluated quadratic storage pulls back its matrix. -/
theorem quadraticStorage_pullback {n : Type*} [Fintype n] [DecidableEq n]
    (S Φ : Matrix n n ℚ) (x : n → ℚ) :
    quadraticStorage S (Φ.mulVec x) = quadraticStorage (Φ.transpose * S * Φ) x := by
  unfold quadraticStorage
  congr 1
  calc
    dotProduct (Φ.mulVec x) (S.mulVec (Φ.mulVec x)) =
        dotProduct x (Φ.transpose.mulVec (S.mulVec (Φ.mulVec x))) := by
      simpa only [Matrix.transpose_transpose] using
        (transpose_pair_paper Φ.transpose x (S.mulVec (Φ.mulVec x))).symm
    _ = dotProduct x ((Φ.transpose * S * Φ).mulVec x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Polarization converse: conservation at every rational state is
exactly the matrix isometry identity for symmetric storage. -/
theorem quadraticStorage_conserved_iff {n : Type*} [Fintype n] [DecidableEq n]
    (S Φ : Matrix n n ℚ) (hS : S.transpose = S) :
    (∀ x : n → ℚ, quadraticStorage S (Φ.mulVec x) = quadraticStorage S x) ↔
      Φ.transpose * S * Φ = S := by
  constructor
  · intro h
    have hs : (Φ.transpose * S * Φ - S).transpose = Φ.transpose * S * Φ - S := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, hS, Matrix.mul_assoc]
    have hz := symmetric_quadratic_zero (Φ.transpose * S * Φ - S) hs (by
      intro x
      have hx := h x
      rw [quadraticStorage_pullback] at hx
      unfold quadraticStorage at hx
      rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith)
    exact sub_eq_zero.mp hz
  · intro h x
    rw [quadraticStorage_pullback, h]

/-- For nondegenerate symmetric storage, vanishing formal derivative is
exactly existence of a skew Hamiltonian factor. -/
theorem quadraticDerivative_zero_iff_hamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) (hS : S.transpose = S) (hdet : S.det ≠ 0) :
    (∀ x : n → ℚ, algebraicDerivative A (quadraticPolynomial S) x = 0) ↔
      ∃ J : Matrix n n ℚ, IsSkew J ∧ A = J * S := by
  rw [quadraticDerivative_zero_iff A S hS]
  constructor
  · intro h
    obtain ⟨hj, heq⟩ := T2_2_converse A S hS hdet h
    exact ⟨A * S⁻¹, hj, heq⟩
  · rintro ⟨J, hj, rfl⟩
    exact T2_1_generator_identity S J hS hj

/-- Under exactly the Cayley denominator receipt, all-state quadratic
conservation is equivalent to infinitesimal matrix conservation. -/
theorem cayley_quadraticStorage_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) (hS : S.transpose = S)
    (hdet : (cayleyDenominator A).det ≠ 0) :
    (∀ x : n → ℚ, quadraticStorage S ((CayleyStep.mk A hdet).matrix.mulVec x) =
      quadraticStorage S x) ↔ A.transpose * S + S * A = 0 := by
  rw [quadraticStorage_conserved_iff S _ hS]
  exact T2_4_cayley_iff ⟨A,hdet⟩ S


/-- Preserving the frozen directed-cycle relation is exactly commuting
with its successor map, even for maps not supplied as bijections. -/
theorem directedCycle_preserves_iff_commutes (g : Fin 3 → Fin 3) :
    Witnesses.directedCycle.Preserves g ↔
      ∀ x : Fin 3, g (Witnesses.sigma x) = Witnesses.sigma (g x) := by
  constructor
  · intro h x
    have hx := h () (![x, Witnesses.sigma x]) (by
      change Witnesses.sigma x = Witnesses.sigma x
      rfl)
    exact hx
  · intro h i xs hx
    change xs (1 : Fin 2) = Witnesses.sigma (xs (0 : Fin 2)) at hx
    change g (xs (1 : Fin 2)) = Witnesses.sigma (g (xs (0 : Fin 2)))
    rw [hx]
    exact h (xs (0 : Fin 2))

/-- Every symmetry of the actual W-D3-0 cycle is one of its three rotations. -/
theorem directedCycle_preservingGroup_iff (g : _root_.Equiv.Perm (Fin 3)) :
    g ∈ preservingGroup Witnesses.directedCycle ↔
      g = 1 ∨ g = Witnesses.sigma ∨ g = Witnesses.sigma ^ 2 := by
  constructor
  · intro hg
    have hc := (directedCycle_preserves_iff_commutes g).mp hg
    have h1 : g 1 = Witnesses.sigma (g 0) := by
      simpa [Witnesses.sigma] using hc 0
    have h2 : g 2 = Witnesses.sigma (g 1) := by
      simpa [Witnesses.sigma] using hc 1
    generalize h0 : g 0 = a
    fin_cases a
    · left
      apply _root_.Equiv.ext
      intro x
      fin_cases x <;> simp [h0, h1, h2, Witnesses.sigma]
    · right; left
      apply _root_.Equiv.ext
      intro x
      fin_cases x <;> simp [h0, h1, h2, Witnesses.sigma]
    · right; right
      apply _root_.Equiv.ext
      intro x
      fin_cases x <;> simp [pow_two, _root_.Equiv.Perm.mul_apply, h0, h1, h2, Witnesses.sigma]
  · rintro (rfl | rfl | rfl)
    · exact (preservingGroup Witnesses.directedCycle).one_mem
    · exact Witnesses.cycleAut.forward
    · exact (preservingGroup Witnesses.directedCycle).pow_mem Witnesses.cycleAut.forward 2

/-- The preserving group of the frozen directed-cycle relation has exactly
identity, `sigma` and `sigma²` as its underlying set. -/
theorem directedCycle_preservingGroup_eq :
    (preservingGroup Witnesses.directedCycle : Set (_root_.Equiv.Perm (Fin 3))) =
      {1, Witnesses.sigma, Witnesses.sigma ^ 2} := by
  ext g
  exact directedCycle_preservingGroup_iff g

end GeneratorCurrency
