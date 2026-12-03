import SPT.LumpingPath

namespace SPT

universe u v w
variable {Z : Type u} {A : Type v} {O : Type w}

/-- Joint law at operator boundaries: one observation before the word and one
    after each operator. A package is a single admitted empirical matrix here;
    its internal evolution/forget/reinstantiate microtrajectory is not sampled. -/
def operatorPathWeight (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ) (word : List O)
    (v : Fin (word.length + 1) → Z) : ℝ :=
  ρ (v 0) * ∏ i : Fin word.length, G (word.get i) (v i.castSucc) (v i.succ)

theorem operatorPathWeight_nonneg (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hG : ∀ o x y, 0 ≤ G o x y) (word : List O)
    (v : Fin (word.length + 1) → Z) : 0 ≤ operatorPathWeight ρ G word v :=
  mul_nonneg (hρ _) (Finset.prod_nonneg (fun _ _ => hG _ _ _))

theorem operatorPathWeight_cons (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ)
    (o : O) (word : List O) (z : Z) (v : Fin (word.length + 1) → Z) :
    operatorPathWeight ρ G (o :: word) (Fin.cons z v) =
      operatorPathWeight (fun y => ρ z * G o z y) G word v := by
  simp only [operatorPathWeight, List.length_cons, Fin.prod_univ_succ,
    List.get_cons_zero, List.get_cons_succ', Fin.cons_zero, Fin.castSucc_zero,
    ← Fin.succ_castSucc, Fin.cons_succ]
  ring

theorem operatorPathWeight_pair (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ)
    (o p : O) (v : Fin 3 → Z) :
    operatorPathWeight ρ G [o,p] v = ρ (v 0) * (G o (v 0) (v 1) * G p (v 1) (v 2)) := by
  change ρ (v 0) * (∏ i : Fin 2, G ([o,p].get i) (v i.castSucc) (v i.succ)) = _
  simp [Fin.prod_univ_succ]

theorem operatorPathWeight_scale_initial (c : ℝ) (ρ : Z → ℝ)
    (G : O → Matrix Z Z ℝ) (word : List O) (v : Fin (word.length + 1) → Z) :
    operatorPathWeight (fun z => c * ρ z) G word v = c * operatorPathWeight ρ G word v := by
  unfold operatorPathWeight
  ring

/-- The homogeneous special case is the actual Markov path weight. -/
theorem operatorPathWeight_constant (ρ : Z → ℝ) (P : Matrix Z Z ℝ)
    (word : List O) :
    operatorPathWeight ρ (fun _ : O => P) word = markovPathWeight ρ P word.length := rfl

/-- Normalization from the actual stochastic generator rows at every word step. -/
theorem operatorPathWeight_total [Fintype Z] (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ)
    (hG : ∀ o, Stochastic (G o)) (word : List O) :
    (∑ v, operatorPathWeight ρ G word v) = ∑ z, ρ z := by
  induction word generalizing ρ with
  | nil =>
    change (∑ v : Fin 1 → Z, operatorPathWeight ρ G ([] : List O) v) = ∑ z, ρ z
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Z)).sum_comp
      (operatorPathWeight ρ G []), Fintype.sum_prod_type]
    simp [Fin.consEquiv, operatorPathWeight]
  | cons o word ih =>
    change (∑ v : Fin (word.length + 2) → Z, operatorPathWeight ρ G (o :: word) v) = ∑ z, ρ z
    rw [← (Fin.consEquiv (fun _ : Fin (word.length + 2) => Z)).sum_comp
      (operatorPathWeight ρ G (o :: word)), Fintype.sum_prod_type]
    change (∑ z, ∑ v, operatorPathWeight ρ G (o :: word) (Fin.cons z v)) = ∑ z, ρ z
    apply Finset.sum_congr rfl
    intro z _
    simp_rw [operatorPathWeight_cons]
    change (∑ v : Fin (word.length + 1) → Z,
      operatorPathWeight (fun y => ρ z * G o z y) G word v) = ρ z
    rw [ih (fun y => ρ z * G o z y)]
    rw [← Finset.mul_sum, (hG o).2 z, mul_one]

/-- Exact recursion of the whole observed word-boundary path law. No Markov
    closure or unique hidden history is assumed. -/
theorem pushed_operatorPath_cons [Fintype Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ) (o : O) (word : List O)
    (a : A) (v : Fin (word.length + 1) → A) :
    finitePush (pathLens r (word.length + 2)) (operatorPathWeight ρ G (o :: word))
      (Fin.cons a v) = ∑ z, if r z = a then finitePush (pathLens r (word.length + 1))
        (operatorPathWeight (fun y => ρ z * G o z y) G word) v else 0 := by
  classical
  simp only [finitePush, Finset.sum_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (word.length + 2) => Z)).sum_comp
    (fun w => if pathLens r (word.length + 2) w = Fin.cons a v then
      operatorPathWeight ρ G (o :: word) w else 0), Fintype.sum_prod_type]
  change (∑ z, ∑ w, if pathLens r (word.length + 2) (Fin.cons z w) = Fin.cons a v then
      operatorPathWeight ρ G (o :: word) (Fin.cons z w) else 0) = _
  simp only [pathLens_cons, Fin.cons_inj, operatorPathWeight_cons]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : r z = a <;> simp [hz]

/-- Generator-by-generator global readout intertwining preserves COMPLETE joint
    boundary paths for every finite word, not only its final matrix product.
    Initial hidden weights may be arbitrary, including correlated and signed. -/
theorem operatorPathWeight_push_lumping [Fintype Z] [Fintype A] [DecidableEq A]
    (r : Z → A) (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, tgt o * lensMatrix r = lensMatrix r * src o) (ρ : Z → ℝ) (word : List O) :
    finitePush (pathLens r (word.length + 1)) (operatorPathWeight ρ tgt word) =
      operatorPathWeight (finitePush r ρ) src word := by
  classical
  induction word generalizing ρ with
  | nil =>
    funext v
    have heq (w : Fin 1 → Z) : pathLens r 1 w = v ↔ r (w 0) = v 0 := by
      constructor
      · intro hh
        exact congrFun hh 0
      · intro hh
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hh
    simp only [finitePush, Finset.sum_filter, operatorPathWeight,
      List.length_nil, Fin.prod_univ_zero, mul_one, heq]
    simpa using (Equiv.funUnique (Fin 1) Z).sum_comp
      (fun z => if r z = v 0 then ρ z else 0)
  | cons o word ih =>
    funext v
    obtain ⟨⟨a,w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (word.length + 2) => A)).surjective v
    change finitePush (pathLens r (word.length + 2)) (operatorPathWeight ρ tgt (o :: word))
      (Fin.cons a w) = operatorPathWeight (finitePush r ρ) src (o :: word) (Fin.cons a w)
    rw [pushed_operatorPath_cons]
    have hinit (z : Z) : finitePush r (fun y => ρ z * tgt o z y) =
        fun b => ρ z * src o (r z) b := by
      rw [finitePush_scale]
      funext b
      rw [lumping_fiber_sum r (tgt o) (src o) (h o)]
    simp_rw [ih, hinit, operatorPathWeight_scale_initial]
    have hterm (z : Z) :
        (if r z = a then ρ z * operatorPathWeight (src o (r z)) src word w else 0) =
        (if r z = a then ρ z else 0) * operatorPathWeight (src o a) src word w := by
      by_cases hz : r z = a <;> simp [hz]
    simp_rw [hterm]
    rw [← Finset.sum_mul, operatorPathWeight_cons, operatorPathWeight_scale_initial]
    simp only [finitePush, Finset.sum_filter]

/-- Additional coarse observations preserve the actual joint law, even when
    their output is not a Markov process. -/
theorem operator_observed_path_law {B : Type*} [Fintype Z] [Fintype A]
    [DecidableEq A] [DecidableEq B]
    (f : A → B) (r : Z → A) (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, tgt o * lensMatrix r = lensMatrix r * src o) (ρ : Z → ℝ) (word : List O) :
    finitePush (pathLens (f ∘ r) (word.length + 1)) (operatorPathWeight ρ tgt word) =
      finitePush (pathLens f (word.length + 1))
        (operatorPathWeight (finitePush r ρ) src word) := by
  have hc : pathLens (f ∘ r) (word.length + 1) =
      pathLens f (word.length + 1) ∘ pathLens r (word.length + 1) := rfl
  rw [hc, ← finitePush_comp, operatorPathWeight_push_lumping r src tgt h]

/-- The extended KL of boundary paths is preserved for the SAME fixed word.
    It compares that word law with its coordinate reversal. It is not a reversed
    protocol/time convention and does not audit hidden package microsteps. -/
theorem operator_observed_path_arrow {B : Type*} [Fintype Z] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (f : A → B) (r : Z → A) (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, tgt o * lensMatrix r = lensMatrix r * src o) (ρ : Z → ℝ) (word : List O) :
    finitePathArrow (word.length + 1)
      (finitePush (pathLens (f ∘ r) (word.length + 1)) (operatorPathWeight ρ tgt word)) =
    finitePathArrow (word.length + 1)
      (finitePush (pathLens f (word.length + 1))
        (operatorPathWeight (finitePush r ρ) src word)) := by
  rw [operator_observed_path_law f r src tgt h]

/-- Fixed deterministic coarse observations obey genuine path-space data
    processing at the word-boundary clock, including singular support. -/
theorem operatorPathArrow_data_processing {B : Type*} [Fintype Z] [Fintype B]
    [DecidableEq B] (f : Z → B) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (G : O → Matrix Z Z ℝ) (hG : ∀ o, Stochastic (G o)) (word : List O) :
    finitePathArrow (word.length + 1)
      (finitePush (pathLens f (word.length + 1)) (operatorPathWeight ρ G word)) ≤
      finitePathArrow (word.length + 1) (operatorPathWeight ρ G word) :=
  finitePathArrow_data_processing _ _ _
    (operatorPathWeight_nonneg ρ G hρ (fun o => (hG o).1) word)

end SPT
