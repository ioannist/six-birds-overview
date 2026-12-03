import SPT.PhysicalBlockClock

namespace SPT

open Matrix
universe u
variable {Z : Type u}

/-- Discard N physical prefix transitions and retain the complete T-step tail. -/
def pathDrop (N T : ℕ) (w : Fin (T + N + 1) → Z) : Fin (T + 1) → Z :=
  fun i => w ⟨N + i.val, by omega⟩

theorem pathDrop_zero (T : ℕ) (w : Fin (T + 1) → Z) : pathDrop 0 T w = w := by
  funext i
  unfold pathDrop
  congr 1
  apply Fin.ext
  simp

theorem pathDrop_cons (N T : ℕ) (z : Z) (w : Fin (T + N + 1) → Z) :
    pathDrop (N + 1) T (Fin.cons z w) = pathDrop N T w := by
  funext i
  unfold pathDrop
  have hi : (⟨N + 1 + i.val, by omega⟩ : Fin (T + (N + 1) + 1)) =
      (⟨N + i.val, by omega⟩ : Fin (T + N + 1)).succ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    ring
  rw [hi,Fin.cons_succ]

/-- Sum the ACTUAL prefix products into R^N, retaining every tail observable.
    This algebraic identity needs no stochasticity or nonnegativity premise. -/
theorem markov_tail_observable_integral [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (N T : ℕ) (H : (Fin (T + 1) → Z) → ℝ) :
    (∑ w, markovPathWeight ρ R (T + N) w * H (pathDrop N T w)) =
      ∑ v, markovPathWeight (ρ ᵥ* R ^ N) R T v * H v := by
  induction N generalizing ρ with
  | zero => simp only [Nat.add_zero,pathDrop_zero,pow_zero,Matrix.vecMul_one]
  | succ N ih =>
    change (∑ w : Fin (T + N + 2) → Z, markovPathWeight ρ R (T + N + 1) w *
      H (pathDrop (N + 1) T w)) = _
    rw [← (Fin.consEquiv (fun _ : Fin (T + N + 2) => Z)).sum_comp
      (fun w => markovPathWeight ρ R (T + N + 1) w * H (pathDrop (N + 1) T w)),
      Fintype.sum_prod_type]
    change (∑ z, ∑ w, markovPathWeight ρ R (T + N + 1) (Fin.cons z w) *
      H (pathDrop (N + 1) T (Fin.cons z w))) = _
    simp_rw [markovPathWeight_cons,pathDrop_cons,ih]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,markovPathWeight_sum_initial]
    have hinit : (fun y => ∑ z, ((fun a => ρ z * R z a) ᵥ* R ^ N) y) =
        ρ ᵥ* R ^ (N + 1) := by
      rw [pow_succ',← Matrix.vecMul_vecMul]
      funext y
      simp only [Matrix.vecMul,dotProduct,Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hinit]

/-- Total helper for rewriting horizon arithmetic. Its intended calls have
    N=T*k; the bound theorem below proves those indices never wrap. -/
def temporalSelect (N k T : ℕ) (w : Fin (N + 1) → Z) : Fin (T + 1) → Z :=
  fun i => w (Fin.ofNat (N + 1) (i.val * k))

/-- Actual uniform temporal sampling at times 0,k,...,kT. Zero block length
    repeats the initial state and is included in the algebraic identity. -/
def temporalPath (k T : ℕ) (w : Fin (T * k + 1) → Z) : Fin (T + 1) → Z :=
  temporalSelect (T * k) k T w

theorem temporalPath_apply (k T : ℕ) (w : Fin (T * k + 1) → Z) (i : Fin (T + 1)) :
    temporalPath k T w i = w ⟨i.val * k, by nlinarith [i.isLt]⟩ := by
  unfold temporalPath temporalSelect
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by nlinarith [i.isLt])

/-- The successor observation map with its physical horizon expanded. -/
def temporalStep (k T : ℕ) (w : Fin (T * k + k + 1) → Z) : Fin (T + 2) → Z :=
  temporalSelect (T * k + k) k (T + 1) w

theorem temporalStep_cons (k T : ℕ) (w : Fin (T * k + k + 1) → Z) :
    temporalStep k T w = Fin.cons (w 0) (temporalPath k T (pathDrop k (T * k) w)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [temporalStep,temporalSelect]
    rfl
  · simp only [temporalStep,temporalSelect,Fin.val_succ,Fin.cons_succ,temporalPath,pathDrop]
    congr 1
    apply Fin.ext
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by nlinarith [j.isLt] : (j.val + 1) * k < T * k + k + 1),
      Nat.mod_eq_of_lt (by nlinarith [j.isLt] : j.val * k < T * k + 1)]
    ring

theorem temporalStep_path_mass [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (k T : ℕ) (a : Z) (v : Fin (T + 1) → Z) :
    finitePush (temporalStep k T) (markovPathWeight ρ R (T * k + k)) (Fin.cons a v) =
      finitePush (temporalPath k T)
        (markovPathWeight (fun b => ρ a * (R ^ k) a b) R (T * k)) v := by
  let σ : Z → ℝ := fun z => if z = a then ρ a else 0
  have hinit : σ ᵥ* R ^ k = fun b => ρ a * (R ^ k) a b := by
    funext b
    simp [σ,Matrix.vecMul,dotProduct]
  calc
    _ = ∑ w, markovPathWeight σ R (T * k + k) w *
        (if temporalPath k T (pathDrop k (T * k) w) = v then 1 else 0) := by
      simp only [finitePush,Finset.sum_filter,temporalStep_cons,Fin.cons_inj]
      apply Finset.sum_congr rfl
      intro w _
      by_cases ha : w 0 = a <;>
        by_cases hv : temporalPath k T (pathDrop k (T * k) w) = v <;>
        simp [markovPathWeight,σ,ha,hv]
    _ = ∑ w, markovPathWeight (σ ᵥ* R ^ k) R (T * k) w *
        (if temporalPath k T w = v then 1 else 0) :=
      markov_tail_observable_integral σ R k (T * k)
        (fun w => if temporalPath k T w = v then 1 else 0)
    _ = _ := by
      rw [hinit]
      simp only [finitePush,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp

/-- COMPLETE equally spaced physical-path pushforward, at EVERY finite block
    length and number of blocks. All intermediate states are actually summed.
    Arbitrary real weights/entries are allowed by this stronger algebraic law. -/
theorem markov_temporal_path_law [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (k T : ℕ) :
    finitePush (temporalPath k T) (markovPathWeight ρ R (T * k)) =
      markovPathWeight ρ (R ^ k) T := by
  induction T generalizing ρ with
  | zero =>
    funext v
    unfold temporalPath
    rw [Nat.zero_mul]
    have ht : temporalSelect (Z := Z) 0 k 0 = id := by
      funext w i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      simp [temporalSelect]
    rw [ht]
    simpa [markovPathWeight] using
      finitePush_equiv (Equiv.refl (Fin 1 → Z)) (markovPathWeight ρ R 0) v
  | succ T ih =>
    funext v
    obtain ⟨⟨a,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (T + 2) => Z)).surjective v
    change finitePush (temporalPath k (T + 1)) (markovPathWeight ρ R ((T + 1) * k))
      (Fin.cons a w) = markovPathWeight ρ (R ^ k) (T + 1) (Fin.cons a w)
    have hs := temporalStep_path_mass ρ R k T a w
    rw [ih (fun b => ρ a * (R ^ k) a b)] at hs
    unfold temporalStep at hs
    unfold temporalPath
    rw [Nat.succ_mul]
    rw [markovPathWeight_cons]
    exact hs

theorem temporalPath_reverse (k T : ℕ) (w : Fin (T * k + 1) → Z) :
    temporalPath k T (pathReverse (T * k + 1) w) =
      pathReverse (T + 1) (temporalPath k T w) := by
  funext i
  unfold temporalPath temporalSelect pathReverse
  congr 1
  apply Fin.ext
  have hi : i.val * k < T * k + 1 := by nlinarith [i.isLt]
  have hr : i.rev.val * k < T * k + 1 := by nlinarith [i.rev.isLt]
  simp only [Fin.val_rev] at hr
  simp only [Fin.val_rev,Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hr]
  have hleft : T * k + 1 - (i.val * k + 1) = T * k - i.val * k := by omega
  have hright : T + 1 - (i.val + 1) = T - i.val := by omega
  rw [hleft,hright,Nat.sub_mul]

theorem temporalPush_reverse [Fintype Z] [DecidableEq Z]
    (k T : ℕ) (p : (Fin (T * k + 1) → Z) → ℝ) :
    finitePush (temporalPath k T) (p ∘ pathReverse (T * k + 1)) =
      finitePush (temporalPath k T) p ∘ pathReverse (T + 1) := by
  funext v
  exact finitePush_reverse (temporalPath k T) (pathReverse (T * k + 1)) (pathReverse (T + 1))
    (pathReverse_involutive _) (pathReverse_involutive _) (temporalPath_reverse k T) p v

/-- Temporal path-space data processing for arbitrary nonnegative finite laws,
    including singular reverse support and zero block length. -/
theorem temporalPathArrow_data_processing [Fintype Z] [DecidableEq Z]
    (k T : ℕ) (p : (Fin (T * k + 1) → Z) → ℝ) (hp : ∀ w, 0 ≤ p w) :
    finitePathArrow (T + 1) (finitePush (temporalPath k T) p) ≤
      finitePathArrow (T * k + 1) p := by
  unfold finitePathArrow
  rw [← temporalPush_reverse]
  exact finiteKL_data_processing _ _ _ hp (fun w => hp (pathReverse _ w))

/-- The actual powered-kernel audit is bounded by the COMPLETE physical audit.
    No equality of audit domains, stationarity or reverse support is assumed. -/
theorem markov_temporal_path_arrow [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (k T : ℕ)
    (hρ : ∀ z, 0 ≤ ρ z) (hR : ∀ x y, 0 ≤ R x y) :
    finitePathArrow (T + 1) (markovPathWeight ρ (R ^ k) T) ≤
      finitePathArrow (T * k + 1) (markovPathWeight ρ R (T * k)) := by
  rw [← markov_temporal_path_law]
  exact temporalPathArrow_data_processing k T _ (markovPathWeight_nonneg ρ R _ hρ hR)

theorem markov_temporal_observed_path_law {B : Type*} [Fintype Z]
    [DecidableEq Z] [DecidableEq B] (f : Z → B)
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (k T : ℕ) :
    finitePush (pathLens f (T + 1) ∘ temporalPath k T) (markovPathWeight ρ R (T * k)) =
      finitePush (pathLens f (T + 1)) (markovPathWeight ρ (R ^ k) T) := by
  rw [← finitePush_comp,markov_temporal_path_law]

/-- The block-clock collapse with its path premise on the ACTUAL physical
    record at 0,k+1,2(k+1), rather than a supplied powered-kernel law. -/
theorem physical_temporal_block_clock_sameRow {A : Type*} [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow (k + 2) (markovPathWeight (encodedInitial π C) R (k + 1)) = 0)
    (hpath : finitePush (pathLens r 3 ∘ temporalPath (k + 1) 2)
      (markovPathWeight (encodedInitial π C) R (2 * (k + 1))) =
        markovPathWeight π (rankOneKernel π) 2) (a b : A) :
    SameRow (C * R) a b := by
  rw [markov_temporal_observed_path_law] at hpath
  exact full_physical_block_clock_sameRow r π hπ hsum C hC hsection R hR k haudit hpath a b

/-- Every fixed positive integer physical clock: observed three-boundary
    simulation is the actual physical temporal marginal; the full block audit
    is matched at its actual initialization. Both path bridges are derived. -/
theorem no_preserved_physical_temporal_block_clock_identity_compilation
    {A X : Type*} [Fintype A] [Fintype Z] [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow (k + 2) (markovPathWeight (encodedInitial π C) R (k + 1)) =
      finitePathArrow 2 (markovPathWeight π (rankOneKernel π) 1))
    (hpath : finitePush (pathLens r 3 ∘ temporalPath (k + 1) 2)
      (markovPathWeight (encodedInitial π C) R (2 * (k + 1))) =
        markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  rw [markov_temporal_observed_path_law] at hpath
  exact no_preserved_full_physical_block_clock_identity_compilation
    r π hπ hsum C hC hsection R hR k haudit hpath a b hne Q U τ

end SPT
