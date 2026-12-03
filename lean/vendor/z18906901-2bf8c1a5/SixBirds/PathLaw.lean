import SixBirds.PathEntropy

open Matrix Finset

namespace SixBirds

noncomputable section

def pathLaw {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ)
    (path : Fin (T + 1) → ι) : ℝ :=
  forwardPathWeight μ P (path 0) (List.ofFn (fun t : Fin T => path t.succ))

def backwardLaw {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ)
    (path : Fin (T + 1) → ι) : ℝ :=
  backwardPathWeight μ P (path 0) (List.ofFn (fun t : Fin T => path t.succ))

lemma transitionWeight_nonneg {ι : Type} (P : Matrix ι ι ℝ)
    (hP : ∀ i j, 0 ≤ P i j) :
    ∀ xs x, 0 ≤ forwardPathWeight.transitionWeight P x xs := by
  intro xs
  induction xs with
  | nil => intro x; exact zero_le_one
  | cons y ys ih => intro x; exact mul_nonneg (hP x y) (ih y)

theorem probability_pathLaw {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P) (T : ℕ) :
    probability (pathLaw μ P T) := by
  constructor
  · intro path
    rw [pathLaw, forwardPathWeight_eq]
    exact mul_nonneg (hμ.1 _) (transitionWeight_nonneg P hP.1 _ _)
  · rw [sum_fin_cons]
    simp only [pathLaw, Fin.cons_zero, Fin.cons_succ, forwardPathWeight_eq]
    simp_rw [← mul_sum, transitionWeight_mass P hP T, mul_one]
    exact hμ.2

def listPathLaw {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : List ι → ℝ
  | [] => 0
  | x :: xs => forwardPathWeight μ P x xs

lemma transitionWeight_append_singleton {ι : Type} (P : Matrix ι ι ℝ)
    (xs : List ι) (x y : ι) :
    forwardPathWeight.transitionWeight P x (xs ++ [y]) =
      forwardPathWeight.transitionWeight P x xs * P (xs.getLastD x) y := by
  induction xs generalizing x with
  | nil => simp [forwardPathWeight.transitionWeight]
  | cons z zs ih =>
    simp only [List.cons_append, forwardPathWeight.transitionWeight,
      List.getLastD_cons, ih, mul_assoc]

lemma forwardPathWeight_append_singleton {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (xs : List ι) (x y : ι) :
    forwardPathWeight μ P x (xs ++ [y]) =
      forwardPathWeight μ P x xs * P (xs.getLastD x) y := by
  simp_rw [forwardPathWeight_eq, transitionWeight_append_singleton]
  ring

lemma listPathLaw_append_singleton {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (xs : List ι) (hx : xs ≠ []) (y : ι) :
    listPathLaw μ P (xs ++ [y]) = listPathLaw μ P xs * P (xs.getLastD y) y := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [List.cons_append, listPathLaw, forwardPathWeight_append_singleton,
      List.getLastD_cons]

/-- The backward product is exactly the probability of the reversed list,
    without using reversibility, stationarity, or positive support. -/
theorem backwardPathWeight_eq_reversed_list {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) :
    ∀ xs x, backwardPathWeight μ P x xs = listPathLaw μ P (xs.reverse ++ [x]) := by
  intro xs
  induction xs with
  | nil => intro x; simp [backwardPathWeight, listPathLaw, forwardPathWeight]
  | cons y ys ih =>
    intro x
    rw [backwardPathWeight, ih y, List.reverse_cons, List.append_assoc]
    rw [← List.append_assoc, listPathLaw_append_singleton μ P (ys.reverse ++ [y]) (by simp) x]
    simp [mul_comm]

def reversePath {ι : Type} {T : ℕ} (path : Fin (T + 1) → ι) : Fin (T + 1) → ι :=
  fun i => path i.rev

@[simp] theorem reversePath_involutive {ι : Type} {T : ℕ} (path : Fin (T + 1) → ι) :
    reversePath (reversePath path) = path := by
  ext i
  simp [reversePath]

lemma ofFn_reversePath {ι : Type} {T : ℕ} (path : Fin (T + 1) → ι) :
    List.ofFn (reversePath path) = (List.ofFn path).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_ofFn, List.length_reverse] at hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, reversePath]
    congr 1
    apply Fin.ext
    simp only [Fin.rev, Fin.val_mk]
    omega

lemma listPathLaw_ofFn {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ)
    (T : ℕ) (path : Fin (T + 1) → ι) :
    listPathLaw μ P (List.ofFn path) = pathLaw μ P T path := by
  rw [List.ofFn_succ]
  rfl

/-- Semantic bridge to reversal pushforward on the original path space. -/
theorem backwardLaw_eq_reversed_pathLaw {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ) (path : Fin (T + 1) → ι) :
    backwardLaw μ P T path = pathLaw μ P T (reversePath path) := by
  rw [backwardLaw, backwardPathWeight_eq_reversed_list, ← listPathLaw_ofFn,
    ofFn_reversePath, List.ofFn_succ, List.reverse_cons]

theorem probability_backwardLaw {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P) (T : ℕ) :
    probability (backwardLaw μ P T) := by
  have h := probability_pathLaw μ P hμ hP T
  constructor
  · intro path; rw [backwardLaw_eq_reversed_pathLaw]; exact h.1 _
  · simp_rw [backwardLaw_eq_reversed_pathLaw]
    let e : Equiv.Perm (Fin (T + 1) → ι) :=
      ⟨reversePath, reversePath, reversePath_involutive, reversePath_involutive⟩
    change (∑ path, pathLaw μ P T (e path)) = 1
    rw [Fintype.sum_equiv e _ _ (fun _ => rfl)]
    exact h.2

theorem stationary_path_audit {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hstat : stationary μ P) (hs : reciprocalSupport μ P) (T : ℕ) :
    probability (pathLaw μ P T) ∧ probability (backwardLaw μ P T) ∧
    (∀ path, pathLaw μ P T path = 0 ↔ backwardLaw μ P T path = 0) ∧
    finitePathKL μ P T = (T : ℝ) * finiteEPR μ P := by
  exact ⟨probability_pathLaw μ P hμ hP T, probability_backwardLaw μ P hμ hP T,
    fun path => pathWeight_reciprocalSupport μ P hs _ _,
    finitePathKL_eq_mul_finiteEPR μ P hP hstat hs T⟩

end
end SixBirds
