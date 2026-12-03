import LeverageLayers.Imports
namespace LeverageLayers.Cubic
open Polynomial Set
noncomputable section

def f (R : Type) [Ring R] : R[X] := X^3 - C 3 * X + 1

/-- Mathlib's explicit cubic record has exactly the frozen polynomial as its toPoly. -/
def cubic : _root_.Cubic ℚ := ⟨1, 0, -3, 1⟩

theorem cubic_toPoly : cubic.toPoly = f ℚ := by
  simp [cubic, _root_.Cubic.toPoly, f, sub_eq_add_neg]

/-- W2: the explicit cubic discriminant b²c² − 4ac³ − 4b³d − 27a²d² + 18abcd. -/
theorem discriminant : cubic.discr = 81 := by
  norm_num [cubic, _root_.Cubic.discr]

theorem degree {R : Type} [Ring R] [Nontrivial R] : (f R).natDegree = 3 := by
  have h : f R = C 1 * X^3 + C 0 * X^2 + C (-3) * X + C 1 := by
    simp [f, sub_eq_add_neg]
  rw [h]
  exact Polynomial.natDegree_cubic (by simp)

theorem monic {R : Type} [Ring R] [Nontrivial R] : (f R).Monic := by
  rw [Monic, Polynomial.leadingCoeff, degree]
  norm_num [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]

theorem eval_formula {R : Type} [CommRing R] (x : R) : (f R).eval x = x^3 - 3*x + 1 := by
  simp [f]

/-- Rational root test: a rational root of this monic integer polynomial must be ±1. -/
theorem no_rational_root (x : ℚ) : ¬(f ℚ).IsRoot x := by
  intro hx
  have hr : aeval x (f ℤ) = 0 := by
    simpa [aeval_def, f, Polynomial.IsRoot] using hx
  obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic (monic (R := ℤ)) hr
  have hd' : z ∣ (1 : ℤ) := by simpa [f] using hd
  have hu : z = 1 ∨ z = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd')
  rcases hu with rfl | rfl <;> norm_num [hz, Polynomial.IsRoot, eval_formula] at hx

theorem irreducible : Irreducible (f ℚ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree]; decide
  · exact no_rational_root

/-- A sign-changing pair yields a root strictly inside, because endpoints are nonroots. -/
theorem root_between (a b : ℝ) (hab : a < b)
    (hs : (f ℝ).eval a < 0 ∧ 0 < (f ℝ).eval b ∨
          (f ℝ).eval b < 0 ∧ 0 < (f ℝ).eval a) :
    ∃ r ∈ Ioo a b, (f ℝ).IsRoot r := by
  have hc : ContinuousOn (fun x => (f ℝ).eval x) (Icc a b) := (f ℝ).continuous.continuousOn
  have ht : ∃ r ∈ Icc a b, (f ℝ).eval r = 0 := by
    rcases hs with hs | hs
    · exact intermediate_value_Icc hab.le hc ⟨hs.1.le, hs.2.le⟩
    · exact intermediate_value_Icc' hab.le hc ⟨hs.1.le, hs.2.le⟩
  obtain ⟨r, hr, he⟩ := ht
  have ha : (f ℝ).eval a ≠ 0 := by rcases hs with h | h <;> linarith [h.1, h.2]
  have hb : (f ℝ).eval b ≠ 0 := by rcases hs with h | h <;> linarith [h.1, h.2]
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h => ha (h ▸ he)),
    lt_of_le_of_ne hr.2 (fun h => hb (h ▸ he))⟩, he⟩

/-- L1-W2: three distinct real roots with complete root coverage and unique roots in each interval. -/
theorem exactly_three_real_roots : ∃ r₁ r₂ r₃ : ℝ,
    r₁ ∈ Ioo (-2) (-1) ∧ r₂ ∈ Ioo 0 1 ∧ r₃ ∈ Ioo 1 2 ∧
    r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
    ∀ x : ℝ, (f ℝ).IsRoot x ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  obtain ⟨r₁, h₁, hr₁⟩ := root_between (-2) (-1) (by norm_num) (by left; norm_num [eval_formula])
  obtain ⟨r₂, h₂, hr₂⟩ := root_between 0 1 (by norm_num) (by right; norm_num [eval_formula])
  obtain ⟨r₃, h₃, hr₃⟩ := root_between 1 2 (by norm_num) (by left; norm_num [eval_formula])
  have h12 : r₁ ≠ r₂ := by linarith [h₁.2, h₂.1]
  have h13 : r₁ ≠ r₃ := by linarith [h₁.2, h₃.1]
  have h23 : r₂ ≠ r₃ := by linarith [h₂.2, h₃.1]
  have hf : f ℝ ≠ 0 := (monic (R := ℝ)).ne_zero
  have hsubset : ({r₁,r₂,r₃} : Finset ℝ) ⊆ (f ℝ).roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hf] <;> assumption
  have hcard : (f ℝ).roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans (by simpa [degree] using Polynomial.card_roots' (f ℝ))
  have heq : ({r₁,r₂,r₃} : Finset ℝ) = (f ℝ).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsubset
    simpa [h12, h13, h23] using hcard
  refine ⟨r₁,r₂,r₃,h₁,h₂,h₃,h12,h13,h23,?_⟩
  intro x
  rw [← Polynomial.mem_roots hf, ← Multiset.mem_toFinset, ← heq]
  simp
end
end LeverageLayers.Cubic
