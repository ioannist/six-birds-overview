import SPT.MarkovPath

namespace SPT

universe u v
variable {Z : Type u} {A : Type v}

theorem pathLens_cons (r : Z → A) {T : ℕ} (z : Z) (v : Fin (T + 1) → Z) :
    pathLens r (T + 2) (Fin.cons z v) = Fin.cons (r z) (pathLens r (T + 1) v) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [pathLens]

theorem markovPathWeight_scale_initial (c : ℝ) (ρ : Z → ℝ) (R : Matrix Z Z ℝ)
    (T : ℕ) (v : Fin (T + 1) → Z) :
    markovPathWeight (fun z => c * ρ z) R T v = c * markovPathWeight ρ R T v := by
  unfold markovPathWeight
  ring

theorem finitePush_scale [Fintype Z] [DecidableEq A] (r : Z → A) (c : ℝ) (ρ : Z → ℝ) :
    finitePush r (fun z => c * ρ z) = fun a => c * finitePush r ρ a := by
  funext a
  simp only [finitePush, Finset.mul_sum]

/-- The matrix lumping equation yields the actual fiber sum, including empty
    fibers. It is not a fitted one-step closure. -/
theorem lumping_fiber_sum [Fintype Z] [Fintype A] [DecidableEq A]
    (r : Z → A) (R : Matrix Z Z ℝ) (P : Matrix A A ℝ)
    (hlump : R * lensMatrix r = lensMatrix r * P) (z : Z) (a : A) :
    finitePush r (R z) a = P (r z) a := by
  have h := congrArg (fun M : Matrix Z A ℝ => M z a) hlump
  simpa [Matrix.mul_apply, lensMatrix, finitePush, Finset.sum_filter] using h

/-- Exact recursion for a pushed Markov path law. This remains valid for lenses
    whose output law is not Markov; no lumpability is assumed in this lemma. -/
theorem pushed_markovPath_cons [Fintype Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ)
    (a : A) (w : Fin (T + 1) → A) :
    finitePush (pathLens r (T + 2)) (markovPathWeight ρ R (T + 1)) (Fin.cons a w) =
      ∑ z, if r z = a then finitePush (pathLens r (T + 1))
        (markovPathWeight (fun y => ρ z * R z y) R T) w else 0 := by
  classical
  simp only [finitePush, Finset.sum_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (T + 2) => Z)).sum_comp
    (fun v => if pathLens r (T + 2) v = Fin.cons a w then markovPathWeight ρ R (T + 1) v else 0),
    Fintype.sum_prod_type]
  change (∑ z, ∑ v, if pathLens r (T + 2) (Fin.cons z v) = Fin.cons a w then
      markovPathWeight ρ R (T + 1) (Fin.cons z v) else 0) = _
  simp only [pathLens_cons, Fin.cons_inj, markovPathWeight_cons]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : r z = a <;> simp [hz]

/-- Whole path law under a GLOBAL deterministic lumping equation. The proof
    conditions on the first hidden state and recurses over every finite horizon.
    Positivity/normalization are separate probability premises, not used to hide
    zeros by division. Initial weights may be arbitrary, including signed. -/
theorem markovPathWeight_push_lumping [Fintype Z] [Fintype A] [DecidableEq A]
    (r : Z → A) (R : Matrix Z Z ℝ) (P : Matrix A A ℝ)
    (hlump : R * lensMatrix r = lensMatrix r * P) (ρ : Z → ℝ) (T : ℕ) :
    finitePush (pathLens r (T + 1)) (markovPathWeight ρ R T) =
      markovPathWeight (finitePush r ρ) P T := by
  classical
  induction T generalizing ρ with
  | zero =>
    funext w
    have heq (v : Fin 1 → Z) : pathLens r 1 v = w ↔ r (v 0) = w 0 := by
      constructor
      · intro h
        exact congrFun h 0
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact h
    simp only [finitePush, Finset.sum_filter, markovPathWeight, Fin.prod_univ_zero, mul_one, heq]
    simpa using (Equiv.funUnique (Fin 1) Z).sum_comp
      (fun z => if r z = w 0 then ρ z else 0)
  | succ T ih =>
    funext v
    obtain ⟨⟨a,w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (T + 2) => A)).surjective v
    change finitePush (pathLens r (T + 2)) (markovPathWeight ρ R (T + 1)) (Fin.cons a w) =
      markovPathWeight (finitePush r ρ) P (T + 1) (Fin.cons a w)
    rw [pushed_markovPath_cons]
    have hinit (z : Z) : finitePush r (fun y => ρ z * R z y) =
        fun b => ρ z * P (r z) b := by
      rw [finitePush_scale]
      funext b
      rw [lumping_fiber_sum r R P hlump]
    simp_rw [ih, hinit, markovPathWeight_scale_initial]
    have hterm (z : Z) :
        (if r z = a then ρ z * markovPathWeight (P (r z)) P T w else 0) =
        (if r z = a then ρ z else 0) * markovPathWeight (P a) P T w := by
      by_cases hz : r z = a <;> simp [hz]
    simp_rw [hterm]
    rw [← Finset.sum_mul, markovPathWeight_cons, markovPathWeight_scale_initial]
    simp only [finitePush, Finset.sum_filter]

theorem markovPathArrow_lumping [Fintype Z] [Fintype A] [DecidableEq A]
    (r : Z → A) (R : Matrix Z Z ℝ) (P : Matrix A A ℝ)
    (hlump : R * lensMatrix r = lensMatrix r * P) (ρ : Z → ℝ) (T : ℕ) :
    finitePathArrow (T + 1) (finitePush (pathLens r (T + 1)) (markovPathWeight ρ R T)) =
      finitePathArrow (T + 1) (markovPathWeight (finitePush r ρ) P T) := by
  rw [markovPathWeight_push_lumping r R P hlump]

theorem finitePush_section [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    (c : A → Z) (r : Z → A) (hsection : ∀ a, r (c a) = a) (ρ : A → ℝ) :
    finitePush r (finitePush c ρ) = ρ := by
  rw [finitePush_comp]
  funext a
  simp [finitePush, Finset.sum_filter, Function.comp_apply, hsection]

end SPT
