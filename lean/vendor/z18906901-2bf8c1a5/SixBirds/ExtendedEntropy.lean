import SixBirds.PathLaw

open Matrix Finset
open scoped ENNReal

namespace SixBirds

noncomputable section

def dominatedSupport {ι : Type} (p q : ι → ℝ) : Prop := ∀ i, p i ≠ 0 → q i ≠ 0

/-- Discrete KL for finite probability vectors, with the one-way-support
    convention represented in extended nonnegative reals. The nonnegativity
    theorem below shows that `ofReal` does not clip a valid finite KL. -/
def extendedKL {ι : Type} [Fintype ι] (p q : ι → ℝ) : ℝ≥0∞ := by
  classical
  exact if dominatedSupport p q then ENNReal.ofReal (∑ i, edgeEntropy (p i) (q i)) else ⊤

lemma edgeEntropy_ge_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a ≠ 0 → b ≠ 0) : a - b ≤ edgeEntropy a b := by
  by_cases ha0 : a = 0
  · simp [ha0, hb]
  have hb0 := hs ha0
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hl := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  have hm := mul_le_mul_of_nonneg_left hl ha
  rw [Real.log_div hb0 ha0] at hm
  have hc : a * (b / a) = b := by field_simp
  simp only [edgeEntropy, ha0, if_false, Real.log_div ha0 hb0]
  nlinarith

theorem finiteKL_nonneg {ι : Type} [Fintype ι]
    (p q : ι → ℝ) (hp : probability p) (hq : probability q)
    (hs : dominatedSupport p q) : 0 ≤ ∑ i, edgeEntropy (p i) (q i) := by
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) =>
    edgeEntropy_ge_sub (p i) (q i) (hp.1 i) (hq.1 i) (hs i))
  rw [sum_sub_distrib, hp.2, hq.2, sub_self] at h
  exact h

/-- On normalized laws with dominated support, the extended value returns the
    original finite KL sum exactly; no negative part was clipped. -/
theorem extendedKL_toReal {ι : Type} [Fintype ι]
    (p q : ι → ℝ) (hp : probability p) (hq : probability q)
    (hs : dominatedSupport p q) :
    (extendedKL p q).toReal = ∑ i, edgeEntropy (p i) (q i) := by
  rw [extendedKL, if_pos hs, ENNReal.toReal_ofReal (finiteKL_nonneg p q hp hq hs)]

def edgeFlux {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) (edge : ι × ι) : ℝ :=
  μ edge.1 * P edge.1 edge.2

def reverseEdgeFlux {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) (edge : ι × ι) : ℝ :=
  μ edge.2 * P edge.2 edge.1

def extendedEPR {ι : Type} [Fintype ι] (μ : ι → ℝ) (P : Matrix ι ι ℝ) : ℝ≥0∞ :=
  extendedKL (edgeFlux μ P) (reverseEdgeFlux μ P)

def extendedPathKL {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ) : ℝ≥0∞ :=
  extendedKL (pathLaw μ P T) (backwardLaw μ P T)

theorem probability_edgeFlux {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P) :
    probability (edgeFlux μ P) := by
  constructor
  · intro edge; exact mul_nonneg (hμ.1 _) (hP.1 _ _)
  · simp only [edgeFlux, Fintype.sum_prod_type, ← mul_sum, hP.2, mul_one]
    exact hμ.2

theorem probability_reverseEdgeFlux {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P) :
    probability (reverseEdgeFlux μ P) := by
  constructor
  · intro edge; exact mul_nonneg (hμ.1 _) (hP.1 _ _)
  · simp only [reverseEdgeFlux, Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [← mul_sum, hP.2, mul_one]
    exact hμ.2

lemma flux_dominatedSupport_iff {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) :
    dominatedSupport (edgeFlux μ P) (reverseEdgeFlux μ P) ↔ reciprocalSupport μ P := by
  constructor
  · intro h i j
    constructor
    · intro hz
      by_contra hn
      exact h (j, i) hn hz
    · intro hz
      by_contra hn
      exact h (i, j) hn hz
  · intro h ⟨i, j⟩ hn hz
    exact hn ((h i j).mpr hz)

theorem extendedEPR_eq_ofReal {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : reciprocalSupport μ P) :
    extendedEPR μ P = ENNReal.ofReal (finiteEPR μ P) := by
  simp only [extendedEPR, extendedKL, (flux_dominatedSupport_iff μ P).mpr hs, if_pos,
    Fintype.sum_prod_type, edgeFlux, reverseEdgeFlux, finiteEPR]

theorem extendedPathKL_eq_ofReal {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : reciprocalSupport μ P) (T : ℕ) :
    extendedPathKL μ P T = ENNReal.ofReal (finitePathKL μ P T) := by
  have hp : dominatedSupport (pathLaw μ P T) (backwardLaw μ P T) := by
    intro path hn hz
    exact hn ((pathWeight_reciprocalSupport μ P hs _ _).mpr hz)
  simp only [extendedPathKL, extendedKL, hp, if_pos, finitePathKL, pathLaw, backwardLaw]

theorem extendedEPR_eq_top_of_nonreciprocal {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : ¬ reciprocalSupport μ P) :
    extendedEPR μ P = ⊤ := by
  simp [extendedEPR, extendedKL, flux_dominatedSupport_iff, hs]

/-- A one-way stationary edge extends to a positive-probability path of every
    positive length, with zero probability under reversal. -/
theorem extendedPathKL_eq_top_of_nonreciprocal {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hstat : stationary μ P) (hs : ¬ reciprocalSupport μ P) :
    ∀ T, 0 < T → extendedPathKL μ P T = ⊤ := by
  have hf : ¬ dominatedSupport (edgeFlux μ P) (reverseEdgeFlux μ P) :=
    fun h => hs ((flux_dominatedSupport_iff μ P).mp h)
  unfold dominatedSupport at hf
  push_neg at hf
  obtain ⟨⟨x, y⟩, hn, hz⟩ := hf
  change μ x * P x y ≠ 0 at hn
  change μ y * P y x = 0 at hz
  have hpos : 0 < μ x * P x y := lt_of_le_of_ne
    (mul_nonneg (hμ.1 x) (hP.1 x y)) (Ne.symm hn)
  have hbound : μ x * P x y ≤ μ y := by
    rw [← hstat y]
    exact single_le_sum (fun i _ => mul_nonneg (hμ.1 i) (hP.1 i y)) (mem_univ x)
  have hypos : 0 < μ y := lt_of_lt_of_le hpos hbound
  have hback : P y x = 0 := (mul_eq_zero.mp hz).resolve_left hypos.ne'
  intro T hT
  cases T with
  | zero => omega
  | succ T =>
    have hex : ∃ xs : Fin T → ι, 0 < forwardPathWeight.transitionWeight P y (List.ofFn xs) := by
      by_contra h
      push_neg at h
      have hn := sum_nonpos (fun xs (_ : xs ∈ (univ : Finset (Fin T → ι))) => h xs)
      rw [transitionWeight_mass P hP T y] at hn
      norm_num at hn
    obtain ⟨xs, hxs⟩ := hex
    let path : Fin ((T + 1) + 1) → ι := Fin.cons x (Fin.cons y xs)
    have hforward : 0 < pathLaw μ P (T + 1) path := by
      simp only [pathLaw, path, Fin.cons_zero, Fin.cons_succ, List.ofFn_cons, forwardPathWeight]
      exact mul_pos hpos hxs
    have hreverse : backwardLaw μ P (T + 1) path = 0 := by
      simp [backwardLaw, path, backwardPathWeight, hback]
    have hnone : ¬ dominatedSupport (pathLaw μ P (T + 1)) (backwardLaw μ P (T + 1)) := by
      intro h
      exact h path hforward.ne' hreverse
    simp [extendedPathKL, extendedKL, hnone]

@[simp] theorem extendedPathKL_zero {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) : extendedPathKL μ P 0 = 0 := by
  have hs : dominatedSupport (pathLaw μ P 0) (backwardLaw μ P 0) := by
    simp [dominatedSupport, pathLaw, backwardLaw, forwardPathWeight, backwardPathWeight]
  simp [extendedPathKL, extendedKL, hs, pathLaw, backwardLaw, forwardPathWeight, backwardPathWeight]

/-- Stationary reversal KL equals horizon times EPR in extended nonnegative
    reals, including one-way edges, zero stationary masses, and T = 0. -/
theorem extendedPathKL_eq_mul_extendedEPR {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hstat : stationary μ P) (T : ℕ) :
    extendedPathKL μ P T = (T : ℝ≥0∞) * extendedEPR μ P := by
  by_cases hs : reciprocalSupport μ P
  · rw [extendedPathKL_eq_ofReal μ P hs, extendedEPR_eq_ofReal μ P hs,
      finitePathKL_eq_mul_finiteEPR μ P hP hstat hs,
      ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]
  · cases T with
    | zero => simp
    | succ T =>
      rw [extendedPathKL_eq_top_of_nonreciprocal μ P hμ hP hstat hs _ (by omega),
        extendedEPR_eq_top_of_nonreciprocal μ P hs]
      simp

theorem extendedPathKL_eq_reversal_KL {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ) :
    extendedPathKL μ P T =
      extendedKL (pathLaw μ P T) (fun path => pathLaw μ P T (reversePath path)) := by
  have h : backwardLaw μ P T = fun path => pathLaw μ P T (reversePath path) :=
    funext (backwardLaw_eq_reversed_pathLaw μ P T)
  rw [extendedPathKL, h]

/-- Rate identity stated directly for the normalized path law and its literal
    reversal, rather than for a separately named backward product. -/
theorem stationary_reversalKL_rate {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hstat : stationary μ P) (T : ℕ) :
    extendedKL (pathLaw μ P T) (fun path => pathLaw μ P T (reversePath path)) =
      (T : ℝ≥0∞) * extendedEPR μ P := by
  rw [← extendedPathKL_eq_reversal_KL, extendedPathKL_eq_mul_extendedEPR μ P hμ hP hstat]

end
end SixBirds
