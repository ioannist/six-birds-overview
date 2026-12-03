import SixBirds.Entropy

open Matrix Finset

namespace SixBirds

lemma edgeEntropy_pair_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a = 0 ↔ b = 0) : 0 ≤ edgeEntropy a b + edgeEntropy b a := by
  by_cases ha0 : a = 0
  · simp [ha0, hs.mp ha0]
  have hb0 : b ≠ 0 := fun h => ha0 (hs.mpr h)
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  simp only [edgeEntropy, ha0, hb0, if_false]
  rw [Real.log_div ha0 hb0, Real.log_div hb0 ha0]
  rcases le_total a b with h | h
  · have hl := (Real.log_le_log_iff hap hbp).mpr h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  · have hl := (Real.log_le_log_iff hbp hap).mpr h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

lemma edgeEntropy_pair_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) : 0 < edgeEntropy a b + edgeEntropy b a := by
  simp only [edgeEntropy, ha.ne', hb.ne', if_false]
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  rcases lt_or_gt_of_ne hne with h | h
  · have hl := Real.log_lt_log ha h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hl)]
  · have hl := Real.log_lt_log hb h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hl)]

lemma two_mul_finiteEPR {ι : Type} [Fintype ι] (μ : ι → ℝ) (P : Matrix ι ι ℝ) :
    2 * finiteEPR μ P = ∑ i, ∑ j,
      (edgeEntropy (μ i * P i j) (μ j * P j i) +
       edgeEntropy (μ j * P j i) (μ i * P i j)) := by
  simp only [finiteEPR, sum_add_distrib]
  rw [sum_comm (f := fun i j => edgeEntropy (μ j * P j i) (μ i * P i j))]
  ring

theorem finiteEPR_nonneg {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : reciprocalSupport μ P) : 0 ≤ finiteEPR μ P := by
  have h : 0 ≤ 2 * finiteEPR μ P := by
    rw [two_mul_finiteEPR]
    exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => edgeEntropy_pair_nonneg _ _
      (mul_nonneg (hμ i) (hP i j)) (mul_nonneg (hμ j) (hP j i)) (hs i j)))
  linarith

theorem finiteEPR_pos_of_unequal_flux {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : reciprocalSupport μ P) (i j : ι)
    (hi : 0 < μ i * P i j) (hj : 0 < μ j * P j i)
    (hne : μ i * P i j ≠ μ j * P j i) : 0 < finiteEPR μ P := by
  have hn (a b : ι) := edgeEntropy_pair_nonneg _ _
    (mul_nonneg (hμ a) (hP a b)) (mul_nonneg (hμ b) (hP b a)) (hs a b)
  have hin : 0 < ∑ b, (edgeEntropy (μ i * P i b) (μ b * P b i) +
      edgeEntropy (μ b * P b i) (μ i * P i b)) := by
    exact sum_pos' (fun b _ => hn i b) ⟨j, mem_univ _, edgeEntropy_pair_pos _ _ hi hj hne⟩
  have hout : 0 < 2 * finiteEPR μ P := by
    rw [two_mul_finiteEPR]
    exact sum_pos' (fun a _ => sum_nonneg (fun b _ => hn a b)) ⟨i, mem_univ _, hin⟩
  linarith

theorem finiteEPR_eq_zero_iff {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : reciprocalSupport μ P) :
    finiteEPR μ P = 0 ↔ detailedBalance μ P := by
  constructor
  · intro hz i j
    by_contra hne
    have hi0 : μ i * P i j ≠ 0 := by
      intro h
      exact hne (h.trans (hs i j |>.mp h).symm)
    have hj0 : μ j * P j i ≠ 0 := fun h => hi0 ((hs i j).mpr h)
    have hi : 0 < μ i * P i j := lt_of_le_of_ne
      (mul_nonneg (hμ i) (hP i j)) (Ne.symm hi0)
    have hj : 0 < μ j * P j i := lt_of_le_of_ne
      (mul_nonneg (hμ j) (hP j i)) (Ne.symm hj0)
    have hp := finiteEPR_pos_of_unequal_flux μ P hμ hP hs i j hi hj hne
    linarith
  · exact finiteEPR_zero_of_detailedBalance μ P

end SixBirds
