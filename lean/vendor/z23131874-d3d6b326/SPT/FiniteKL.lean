import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SPT

open InformationTheory

universe u v
variable {A : Type u} {B : Type v}

/-- Finite absolute continuity; zero reference mass cannot hide positive mass. -/
def SupportedBy (p q : A → ℝ) : Prop := ∀ i, q i = 0 → p i = 0

/-- Extended relative entropy. The nonnegative f-divergence form includes the
    mass correction; for equal total masses it is precisely the usual KL sum.
    The singular-support branch is infinity, not Real.log's value at zero. -/
noncomputable def finiteKL [Fintype A] (p q : A → ℝ) : ENNReal := by
  classical
  exact if SupportedBy p q then
    ENNReal.ofReal (∑ i, q i * klFun (p i / q i)) else ⊤

/-- Actual deterministic pushforward, without a Markov closure or truncation. -/
def finitePush [Fintype A] [DecidableEq B] (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = b), p i

theorem finitePush_nonneg [Fintype A] [DecidableEq B]
    (f : A → B) {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (b : B) :
    0 ≤ finitePush f p b := Finset.sum_nonneg (fun i _ => hp i)

theorem finitePush_total [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) : (∑ b, finitePush f p b) = ∑ i, p i :=
  Finset.sum_fiberwise _ _ _

/-- Deterministic pushforwards compose on the actual complete law. -/
theorem finitePush_comp {C : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) (p : A → ℝ) :
    finitePush g (finitePush f p) = finitePush (g ∘ f) p := by
  funext c
  simp only [finitePush, Finset.sum_filter, Function.comp_apply]
  have hi (b : B) :
      (if g b = c then ∑ a, if f a = b then p a else 0 else 0) =
      ∑ a, if g b = c then (if f a = b then p a else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem finitePush_supported [Fintype A] [DecidableEq B]
    (f : A → B) {p q : A → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : SupportedBy p q) : SupportedBy (finitePush f p) (finitePush f q) := by
  intro b hb
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ.filter (fun i => f i = b)) (fun i _ => hq i)).mp hb
  apply Finset.sum_eq_zero
  intro i hi
  exact hs i (hzero i hi)

/-- The finite log-sum inequality, expressed using the nonnegative KL function.
    Zero weights and an empty fiber are included. -/
theorem finite_log_sum (s : Finset A) (p q : A → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∀ i ∈ s, q i = 0 → p i = 0) :
    (∑ i ∈ s, q i) * klFun ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, q i * klFun (p i / q i) := by
  have hQ : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg hq
  by_cases hz : (∑ i ∈ s, q i) = 0
  · rw [hz, zero_mul]
    exact Finset.sum_nonneg (fun i hi =>
      mul_nonneg (hq i hi) (klFun_nonneg (div_nonneg (hp i hi) (hq i hi))))
  · have hsum : (∑ i ∈ s, q i / (∑ j ∈ s, q j)) = 1 := by
      rw [← Finset.sum_div, div_self hz]
    have hj := convexOn_klFun.map_sum_le
      (t := s) (w := fun i => q i / (∑ j ∈ s, q j)) (p := fun i => p i / q i)
      (fun i hi => div_nonneg (hq i hi) hQ) hsum
      (fun i hi => div_nonneg (hp i hi) (hq i hi))
    simp only [smul_eq_mul] at hj
    have hcenter : (∑ i ∈ s, (q i / (∑ j ∈ s, q j)) * (p i / q i)) =
        (∑ i ∈ s, p i) / (∑ i ∈ s, q i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hqi : q i = 0
      · simp [hqi, hs i hi hqi]
      · field_simp
    rw [hcenter] at hj
    have hm := mul_le_mul_of_nonneg_left hj hQ
    calc
      (∑ i ∈ s, q i) * klFun ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
          (∑ i ∈ s, q i) * (∑ i ∈ s,
            (q i / (∑ j ∈ s, q j)) * klFun (p i / q i)) := hm
      _ = ∑ i ∈ s, q i * klFun (p i / q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        field_simp

/-- Data processing for the genuine pushed-forward finite laws, including
    unused labels and singular support giving infinite source KL. -/
theorem finiteKL_data_processing [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p q : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    finiteKL (finitePush f p) (finitePush f q) ≤ finiteKL p q := by
  classical
  by_cases hs : SupportedBy p q
  · simp only [finiteKL, if_pos hs, if_pos (finitePush_supported f hq hs)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (∑ b, finitePush f q b * klFun (finitePush f p b / finitePush f q b)) ≤
          ∑ b, ∑ i ∈ Finset.univ.filter (fun i => f i = b), q i * klFun (p i / q i) := by
        apply Finset.sum_le_sum
        intro b _
        exact finite_log_sum _ _ _ (fun i _ => hp i) (fun i _ => hq i)
          (fun i _ => hs i)
      _ = ∑ i, q i * klFun (p i / q i) := Finset.sum_fiberwise _ _ _
  · simp only [finiteKL, if_neg hs]
    exact le_top

/-- Singular support is a mathematical infinity, even for extremely rare mass. -/
theorem finiteKL_of_not_supported [Fintype A] {p q : A → ℝ}
    (hs : ¬ SupportedBy p q) : finiteKL p q = ⊤ := by
  classical
  simp [finiteKL, hs]

theorem finiteKL_ne_top_iff [Fintype A] (p q : A → ℝ) :
    finiteKL p q ≠ ⊤ ↔ SupportedBy p q := by
  classical
  by_cases hs : SupportedBy p q <;> simp [finiteKL, hs]

/-- The mass-correction identity is algebraic; it does not hide negative KL
    behind conversion to ENNReal. Probability applications have equal masses. -/
theorem finite_kl_mass_correction [Fintype A] (p q : A → ℝ)
    (hs : SupportedBy p q) :
    (∑ i, q i * klFun (p i / q i)) =
      (∑ i, p i * Real.log (p i / q i)) + (∑ i, q i) - (∑ i, p i) := by
  have hterm (i : A) : q i * klFun (p i / q i) =
      p i * Real.log (p i / q i) + q i - p i := by
    by_cases hq : q i = 0
    · simp [hq, hs i hq]
    · rw [klFun_apply]
      field_simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The ordinary equal-mass logarithmic sum is nonnegative BEFORE conversion
    to ENNReal. Nonnegative laws and support are visible premises. -/
theorem finite_log_kl_nonneg [Fintype A] (p q : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : SupportedBy p q) (hmass : (∑ i, p i) = ∑ i, q i) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have heq := finite_kl_mass_correction p q hs
  rw [hmass, add_sub_cancel_right] at heq
  rw [← heq]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i))))

/-- For equal-mass laws, including probability laws, the f-divergence is the
    usual finite KL sum with the zero-mass convention. -/
theorem finiteKL_eq_log_sum [Fintype A] (p q : A → ℝ)
    (hs : SupportedBy p q) (hmass : (∑ i, p i) = ∑ i, q i) :
    finiteKL p q = ENNReal.ofReal (∑ i, p i * Real.log (p i / q i)) := by
  classical
  simp only [finiteKL, if_pos hs]
  rw [finite_kl_mass_correction p q hs, hmass, add_sub_cancel_right]

/-- Equality detection includes zeros; strict positivity of all atoms is not
    smuggled into the zero-divergence statement. -/
theorem finiteKL_eq_zero_iff [Fintype A] (p q : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : finiteKL p q = 0 ↔ p = q := by
  classical
  constructor
  · intro hzero
    have hs : SupportedBy p q := (finiteKL_ne_top_iff p q).mp (by rw [hzero]; simp)
    have hn (i : A) : 0 ≤ q i * klFun (p i / q i) :=
      mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i)))
    have hsum : (∑ i, q i * klFun (p i / q i)) = 0 := by
      have hle : (∑ i, q i * klFun (p i / q i)) ≤ 0 := by
        simpa only [finiteKL, if_pos hs, ENNReal.ofReal_eq_zero] using hzero
      exact le_antisymm hle (Finset.sum_nonneg (fun i _ => hn i))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum
    funext i
    by_cases hqi : q i = 0
    · exact (hs i hqi).trans hqi.symm
    · have hfun : klFun (p i / q i) = 0 :=
        (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left hqi
      have hr := (klFun_eq_zero_iff (div_nonneg (hp i) (hq i))).mp hfun
      exact (div_eq_one_iff_eq hqi).mp hr
  · intro heq
    subst q
    have hs : SupportedBy p p := fun _ h => h
    simp only [finiteKL, if_pos hs]
    have hterm (i : A) : p i * klFun (p i / p i) = 0 := by
      by_cases hi : p i = 0
      · simp [hi]
      · simp [div_self hi, klFun_one]
    simp [hterm]

/-- Bijective state reencoding preserves the entire extended divergence,
    including which singular cases have value infinity. -/
theorem finiteKL_reencoding [Fintype A] [Fintype B]
    (c : A ≃ B) (p q : A → ℝ) :
    finiteKL (p ∘ c.symm) (q ∘ c.symm) = finiteKL p q := by
  classical
  have hsupport : SupportedBy (p ∘ c.symm) (q ∘ c.symm) ↔ SupportedBy p q := by
    constructor
    · intro h i hi
      simpa only [Function.comp_apply, c.symm_apply_apply] using h (c i) (by simpa using hi)
    · intro h b hb
      exact h (c.symm b) hb
  by_cases hs : SupportedBy p q
  · have hs' := hsupport.mpr hs
    simp only [finiteKL, if_pos hs, if_pos hs', Function.comp_apply]
    congr 1
    exact c.symm.sum_comp (fun i => q i * klFun (p i / q i))
  · have hs' : ¬ SupportedBy (p ∘ c.symm) (q ∘ c.symm) := fun h => hs (hsupport.mp h)
    simp only [finiteKL, if_neg hs, if_neg hs']

theorem finitePush_equiv [Fintype A] [DecidableEq B]
    (c : A ≃ B) (p : A → ℝ) (b : B) : finitePush c p b = p (c.symm b) := by
  classical
  simp only [finitePush, Finset.sum_filter]
  have hiff (i : A) : c i = b ↔ i = c.symm b := by
    constructor
    · intro h
      simpa only [c.symm_apply_apply] using congrArg c.symm h
    · intro h
      rw [h, c.apply_symm_apply]
  simp_rw [hiff]
  simp

end SPT
