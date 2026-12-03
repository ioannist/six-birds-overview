import SixBirds.EntropyPositivity

open Matrix Finset

namespace SixBirds

noncomputable section

lemma sum_fin_cons {ι : Type} [Fintype ι] (T : ℕ)
    (f : (Fin (T + 1) → ι) → ℝ) :
    (∑ path, f path) = ∑ x, ∑ xs : Fin T → ι, f (Fin.cons x xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => ι)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

def edgeLog {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) (x y : ι) : ℝ :=
  Real.log ((μ x * P x y) / (μ y * P y x))

def pathAction {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : ι → List ι → ℝ
  | _, [] => 0
  | x, y :: ys => edgeLog μ P x y + pathAction μ P y ys

theorem pathWeight_reciprocalSupport {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : reciprocalSupport μ P) :
    ∀ xs x, forwardPathWeight μ P x xs = 0 ↔ backwardPathWeight μ P x xs = 0 := by
  intro xs
  induction xs with
  | nil => intro x; rfl
  | cons y ys ih =>
    intro x
    have ht := ih y
    rw [forwardPathWeight_eq] at ht
    have he := hs x y
    simp only [mul_eq_zero] at he ht
    simp only [forwardPathWeight, backwardPathWeight, mul_eq_zero]
    tauto

theorem path_log_ratio_eq_action {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : reciprocalSupport μ P) :
    ∀ xs x, forwardPathWeight μ P x xs ≠ 0 →
      Real.log (forwardPathWeight μ P x xs / backwardPathWeight μ P x xs) =
        pathAction μ P x xs := by
  intro xs
  induction xs with
  | nil => intro x hx; simp [forwardPathWeight, backwardPathWeight, pathAction]
  | cons y ys ih =>
    intro x hx
    have hprod : (μ x * P x y) * forwardPathWeight.transitionWeight P y ys ≠ 0 := hx
    have he := (mul_ne_zero_iff.mp hprod).1
    have hw := (mul_ne_zero_iff.mp hprod).2
    have hr : μ y * P y x ≠ 0 := fun h => he ((hs x y).mpr h)
    have hy := (mul_ne_zero_iff.mp hr).1
    have hback := (mul_ne_zero_iff.mp hr).2
    have htail : forwardPathWeight μ P y ys ≠ 0 := by
      rw [forwardPathWeight_eq]
      exact mul_ne_zero hy hw
    have hrev : backwardPathWeight μ P y ys ≠ 0 := fun h =>
      htail ((pathWeight_reciprocalSupport μ P hs ys y).mpr h)
    have hratio : forwardPathWeight μ P x (y :: ys) / backwardPathWeight μ P x (y :: ys) =
        ((μ x * P x y) / (μ y * P y x)) *
          (forwardPathWeight μ P y ys / backwardPathWeight μ P y ys) := by
      rw [forwardPathWeight, backwardPathWeight, forwardPathWeight_eq]
      field_simp
    rw [hratio, Real.log_mul (div_ne_zero he hr) (div_ne_zero htail hrev), ih y htail]
    rfl

theorem path_edgeEntropy_eq_action {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hs : reciprocalSupport μ P) (x : ι) (xs : List ι) :
    edgeEntropy (forwardPathWeight μ P x xs) (backwardPathWeight μ P x xs) =
      forwardPathWeight μ P x xs * pathAction μ P x xs := by
  by_cases hx : forwardPathWeight μ P x xs = 0
  · simp [hx]
  · simp only [edgeEntropy, hx, if_false, path_log_ratio_eq_action μ P hs xs x hx]

theorem transitionWeight_mass {ι : Type} [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : stochastic P) :
    ∀ T x, (∑ xs : Fin T → ι, forwardPathWeight.transitionWeight P x (List.ofFn xs)) = 1 := by
  intro T
  induction T with
  | zero => intro x; simp [forwardPathWeight.transitionWeight]
  | succ T ih =>
    intro x
    rw [sum_fin_cons]
    simp only [List.ofFn_cons, forwardPathWeight.transitionWeight, ← mul_sum, ih, mul_one]
    exact hP.2 x

def conditionalAction {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (x : ι) (T : ℕ) : ℝ :=
  ∑ xs : Fin T → ι, forwardPathWeight.transitionWeight P x (List.ofFn xs) *
    pathAction μ P x (List.ofFn xs)

lemma conditionalAction_zero {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (x : ι) : conditionalAction μ P x 0 = 0 := by
  simp [conditionalAction, pathAction]

lemma conditionalAction_succ {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hP : stochastic P) (x : ι) (T : ℕ) :
    conditionalAction μ P x (T + 1) =
      ∑ y, P x y * (edgeLog μ P x y + conditionalAction μ P y T) := by
  unfold conditionalAction
  rw [sum_fin_cons]
  simp only [List.ofFn_cons, forwardPathWeight.transitionWeight, pathAction]
  apply sum_congr rfl
  intro y _
  simp_rw [mul_add, sum_add_distrib]
  rw [show (∑ xs : Fin T → ι,
      P x y * forwardPathWeight.transitionWeight P y (List.ofFn xs) * edgeLog μ P x y) =
      P x y * edgeLog μ P x y *
        ∑ xs : Fin T → ι, forwardPathWeight.transitionWeight P y (List.ofFn xs) by
    simp_rw [mul_right_comm (P x y) _ (edgeLog μ P x y)]
    rw [← mul_sum]]
  rw [transitionWeight_mass P hP T y, mul_one]
  simp_rw [mul_assoc, ← mul_sum]

lemma edgeEntropy_eq_mul_log (a b : ℝ) : edgeEntropy a b = a * Real.log (a / b) := by
  by_cases ha : a = 0 <;> simp [edgeEntropy, ha]

theorem stationary_action_expectation {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hP : stochastic P) (hμ : stationary μ P) :
    ∀ T, (∑ x, μ x * conditionalAction μ P x T) = (T : ℝ) * finiteEPR μ P := by
  intro T
  induction T with
  | zero => simp [conditionalAction_zero]
  | succ T ih =>
    simp_rw [conditionalAction_succ μ P hP, mul_sum, mul_add, sum_add_distrib]
    have hfirst : (∑ x, ∑ y, μ x * (P x y * edgeLog μ P x y)) = finiteEPR μ P := by
      simp [finiteEPR, edgeEntropy_eq_mul_log, edgeLog, mul_assoc]
    have htail : (∑ x, ∑ y, μ x * (P x y * conditionalAction μ P y T)) =
        ∑ y, μ y * conditionalAction μ P y T := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      simp_rw [← mul_assoc]
      rw [← sum_mul, hμ y]
    rw [hfirst, htail, ih]
    push_cast
    ring

/-- The general stationary finite-support path-rate identity, including zero
    stationary masses and missing edges. No irreducibility or strict positivity
    assumptions are used. -/
theorem finitePathKL_eq_mul_finiteEPR {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hP : stochastic P)
    (hμ : stationary μ P) (hs : reciprocalSupport μ P) (T : ℕ) :
    finitePathKL μ P T = (T : ℝ) * finiteEPR μ P := by
  unfold finitePathKL
  rw [sum_fin_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  simp_rw [path_edgeEntropy_eq_action μ P hs, forwardPathWeight_eq, mul_assoc,
    ← mul_sum]
  exact stationary_action_expectation μ P hP hμ T

end
end SixBirds
