import SPT.ClockAuditBoundary

namespace SPT

open Matrix

universe u v
variable {Z : Type u} {A : Type v}

/-- Actual number of directed physical edges in a complete path. -/
noncomputable def physicalEdgeCount [DecidableEq Z] (T : ℕ)
    (x y : Z) (w : Fin (T + 1) → Z) : ℝ :=
  ∑ i : Fin T, lensMatrix id (w i.castSucc) x * lensMatrix id (w i.succ) y

theorem physicalEdgeCount_cons [DecidableEq Z] (T : ℕ)
    (x y z : Z) (w : Fin (T + 1) → Z) :
    physicalEdgeCount (T + 1) x y (Fin.cons z w) =
      lensMatrix id z x * lensMatrix id (w 0) y + physicalEdgeCount T x y w := by
  simp only [physicalEdgeCount, Fin.sum_univ_succ, Fin.castSucc_zero,
    Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]

theorem physicalEdgeCount_reverse [DecidableEq Z] (T : ℕ)
    (x y : Z) (w : Fin (T + 1) → Z) :
    physicalEdgeCount T x y (pathReverse (T + 1) w) = physicalEdgeCount T y x w := by
  simp only [physicalEdgeCount, pathReverse, Fin.rev_castSucc, Fin.rev_succ]
  simpa only [mul_comm] using Equiv.sum_comp (Fin.revPerm (n := T))
    (fun i : Fin T => lensMatrix id (w i.succ) x * lensMatrix id (w i.castSucc) y)

/-- The accumulated actual pre-edge marginals. Recursion retains the physical
    initialization; it does not replace it by a stationary law. -/
noncomputable def physicalOccupation [Fintype Z] (ρ : Z → ℝ)
    (R : Matrix Z Z ℝ) : ℕ → Z → ℝ
  | 0 => 0
  | T + 1 => ρ + physicalOccupation (ρ ᵥ* R) R T

theorem physicalOccupation_nonneg [Fintype Z] (ρ : Z → ℝ)
    (R : Matrix Z Z ℝ) (hρ : ∀ z, 0 ≤ ρ z) (hR : ∀ x y, 0 ≤ R x y) (T : ℕ) :
    ∀ z, 0 ≤ physicalOccupation ρ R T z := by
  induction T generalizing ρ with
  | zero => intro z; simp [physicalOccupation]
  | succ T ih =>
    intro z
    exact add_nonneg (hρ z) (ih (ρ ᵥ* R)
      (fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hρ x) (hR x y))) z)

theorem physicalOccupation_covers [Fintype Z] (ρ : Z → ℝ)
    (R : Matrix Z Z ℝ) (hρ : ∀ z, 0 ≤ ρ z) (hR : ∀ x y, 0 ≤ R x y)
    (T : ℕ) (z : Z) : ρ z ≤ physicalOccupation ρ R (T + 1) z := by
  exact le_add_of_nonneg_right (physicalOccupation_nonneg (ρ ᵥ* R) R
    (fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hρ x) (hR x y))) hR T z)

/-- The recursive occupation is exactly the finite sum of all initialized
    physical marginals BEFORE each edge. -/
theorem physicalOccupation_eq_sum [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ) (z : Z) :
    physicalOccupation ρ R T z = ∑ i : Fin T, (ρ ᵥ* R ^ i.val) z := by
  induction T generalizing ρ with
  | zero => simp [physicalOccupation]
  | succ T ih =>
    rw [physicalOccupation, Pi.add_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Matrix.vecMul_one, Fin.val_succ]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', Matrix.vecMul_vecMul]

/-- First-coordinate marginal of the actual whole Markov path law. Suffix
    normalization is derived from stochastic rows for every horizon. -/
theorem markov_first_observable_integral [Fintype Z] (ρ : Z → ℝ)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (T : ℕ) (g : Z → ℝ) :
    (∑ w, markovPathWeight ρ R T w * g (w 0)) = ∑ z, ρ z * g z := by
  simpa only [markovPathWeight, mul_assoc, mul_comm, mul_left_comm] using
    markovPathWeight_total (fun z => ρ z * g z) R hR T

/-- Finite mixtures are evaluated using the actual initial-weight products. -/
theorem markovPathWeight_sum_initial [Fintype A] (ρ : A → Z → ℝ)
    (R : Matrix Z Z ℝ) (T : ℕ) (w : Fin (T + 1) → Z) :
    (∑ a, markovPathWeight (ρ a) R T w) =
      markovPathWeight (fun z => ∑ a, ρ a z) R T w := by
  simp only [markovPathWeight, Finset.sum_mul]

/-- Expected edge counts are the occupation weight times the ACTUAL physical
    transition entry. This is a derived path-to-matrix bridge, not a field. -/
theorem markov_expected_edge_count [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (hR : Stochastic R) (T : ℕ) (x y : Z) :
    (∑ w, markovPathWeight ρ R T w * physicalEdgeCount T x y w) =
      physicalOccupation ρ R T x * R x y := by
  induction T generalizing ρ with
  | zero => simp [physicalEdgeCount, physicalOccupation]
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T + 2) => Z)).sum_comp
      (fun w => markovPathWeight ρ R (T + 1) w * physicalEdgeCount (T + 1) x y w),
      Fintype.sum_prod_type]
    change (∑ z, ∑ w, markovPathWeight ρ R (T + 1) (Fin.cons z w) *
      physicalEdgeCount (T + 1) x y (Fin.cons z w)) = _
    simp_rw [markovPathWeight_cons, physicalEdgeCount_cons, mul_add,
      Finset.sum_add_distrib]
    have hfirst (z : Z) :
        (∑ w, markovPathWeight (fun a => ρ z * R z a) R T w *
          (lensMatrix id z x * lensMatrix id (w 0) y)) =
        lensMatrix id z x * (ρ z * R z y) := by
      calc
        _ = lensMatrix id z x * (∑ w,
          markovPathWeight (fun a => ρ z * R z a) R T w * lensMatrix id (w 0) y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          ring
        _ = _ := by
          rw [markov_first_observable_integral (fun a => ρ z * R z a) R hR T
            (fun a => lensMatrix id a y)]
          simp [lensMatrix]
    simp_rw [hfirst]
    have htail : (∑ z, ∑ w, markovPathWeight (fun a => ρ z * R z a) R T w *
        physicalEdgeCount T x y w) =
        ∑ w, markovPathWeight (ρ ᵥ* R) R T w * physicalEdgeCount T x y w := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, markovPathWeight_sum_initial]
      rfl
    rw [htail, ih]
    have hsum : (∑ z, lensMatrix id z x * (ρ z * R z y)) = ρ x * R x y := by
      simp [lensMatrix]
    rw [hsum]
    simp only [physicalOccupation, Pi.add_apply]
    ring

/-- Zero FULL physical block KL derives a covering reversible occupation
    weight for R itself. No stationary initial law or supplied DB is needed. -/
theorem zero_physical_block_audit_occupation_detailedBalance
    [Fintype Z] [DecidableEq Z] (ρ : Z → ℝ) (R : Matrix Z Z ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hR : Stochastic R) (T : ℕ)
    (haudit : finitePathArrow (T + 1) (markovPathWeight ρ R T) = 0) :
    DetailedBalance (physicalOccupation ρ R T) R := by
  have he := (finitePathArrow_eq_zero_iff _ _ (markovPathWeight_nonneg ρ R T hρ hR.1)).mp haudit
  intro x y
  rw [← markov_expected_edge_count ρ R hR T x y,
    ← markov_expected_edge_count ρ R hR T y x]
  let e : (Fin (T + 1) → Z) ≃ (Fin (T + 1) → Z) :=
    ⟨pathReverse (T + 1), pathReverse (T + 1),
      pathReverse_involutive (T + 1), pathReverse_involutive (T + 1)⟩
  have hs := e.sum_comp (fun w => markovPathWeight ρ R T w * physicalEdgeCount T y x w)
  simpa only [e, Equiv.coe_fn_mk, ← he, physicalEdgeCount_reverse] using hs

/-- Terminal marginal computed directly from all actual path products. No
    stochasticity, stationarity or nonnegativity is needed for this algebra. -/
theorem markov_terminal_observable_integral [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ) (g : Z → ℝ) :
    (∑ w, markovPathWeight ρ R T w * g (w (Fin.last T))) =
      ∑ x, ρ x * (R ^ T *ᵥ g) x := by
  induction T generalizing ρ with
  | zero =>
    simpa [markovPathWeight] using
      (Equiv.funUnique (Fin 1) Z).sum_comp (fun z => ρ z * g z)
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T + 2) => Z)).sum_comp
      (fun w => markovPathWeight ρ R (T + 1) w * g (w (Fin.last (T + 1)))),
      Fintype.sum_prod_type]
    change (∑ z : Z, ∑ w : Fin (T + 1) → Z,
      markovPathWeight ρ R (T + 1) (Fin.cons z w) *
      g ((Fin.cons z w : Fin (T + 2) → Z) (Fin.last (T + 1)))) = _
    simp_rw [markovPathWeight_cons, Fin.cons_last, ih]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The full first/last observable, needed to derive the actual block-kernel
    audit from the physical path instead of supplying it independently. -/
theorem markov_first_last_observable_integral [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ) (g h : Z → ℝ) :
    (∑ w, markovPathWeight ρ R T w * g (w 0) * h (w (Fin.last T))) =
      ∑ x, ρ x * g x * (R ^ T *ᵥ h) x := by
  simpa only [markovPathWeight, mul_assoc, mul_comm, mul_left_comm] using
    markov_terminal_observable_integral (fun z => ρ z * g z) R T h

/-- Each actual endpoint pair has its genuine R^T matrix-product mass. -/
theorem markov_endpoint_pair_integral [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ) (x y : Z) :
    (∑ w, markovPathWeight ρ R T w * lensMatrix id (w 0) x *
      lensMatrix id (w (Fin.last T)) y) = ρ x * (R ^ T) x y := by
  rw [markov_first_last_observable_integral ρ R T
    (fun a => lensMatrix id a x) (fun a => lensMatrix id a y)]
  simp [Matrix.mulVec, dotProduct, lensMatrix]

/-- FULL physical block reversal invariance also gives detailed balance of
    its true endpoint kernel at the ACTUAL initialization. -/
theorem zero_physical_block_audit_endpoint_detailedBalance
    [Fintype Z] [DecidableEq Z] (ρ : Z → ℝ) (R : Matrix Z Z ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hR : Stochastic R) (T : ℕ)
    (haudit : finitePathArrow (T + 1) (markovPathWeight ρ R T) = 0) :
    DetailedBalance ρ (R ^ T) := by
  have he := (finitePathArrow_eq_zero_iff _ _ (markovPathWeight_nonneg ρ R T hρ hR.1)).mp haudit
  intro x y
  rw [← markov_endpoint_pair_integral ρ R T x y,
    ← markov_endpoint_pair_integral ρ R T y x]
  let e : (Fin (T + 1) → Z) ≃ (Fin (T + 1) → Z) :=
    ⟨pathReverse (T + 1), pathReverse (T + 1),
      pathReverse_involutive (T + 1), pathReverse_involutive (T + 1)⟩
  have hs := Equiv.sum_comp e (fun w => markovPathWeight ρ R T w *
    lensMatrix id (w 0) y * lensMatrix id (w (Fin.last T)) x)
  simpa only [e, Equiv.coe_fn_mk, ← he, pathReverse, Fin.rev_zero, Fin.rev_last,
    mul_assoc, mul_comm, mul_left_comm] using hs

/-- Actual endpoint pushforward of a physical path. Its entries are computed
    by summing the real physical products, including all zero coordinates. -/
theorem markov_endpoint_pair_push [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (T : ℕ) (x y : Z) :
    finitePush (fun w : Fin (T + 1) → Z => (w 0,w (Fin.last T)))
      (markovPathWeight ρ R T) (x,y) = ρ x * (R ^ T) x y := by
  rw [← markov_endpoint_pair_integral ρ R T x y]
  simp only [finitePush, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hx : w 0 = x <;> by_cases hy : w (Fin.last T) = y <;>
    simp [lensMatrix, hx, hy]

/-- The physical block audit itself supplies the endpoint audit. -/
theorem zero_physical_block_audit_endpoint_arrow
    [Fintype Z] [DecidableEq Z] (ρ : Z → ℝ) (R : Matrix Z Z ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hR : Stochastic R) (T : ℕ)
    (haudit : finitePathArrow (T + 1) (markovPathWeight ρ R T) = 0) :
    finitePathArrow 2 (markovPathWeight ρ (R ^ T) 1) = 0 :=
  detailedBalance_pathArrow_zero ρ (R ^ T) hρ (stochastic_pow hR T)
    (zero_physical_block_audit_endpoint_detailedBalance ρ R hρ hR T haudit) 1

/-- General physical-block version of the clock collapse. ALL physical
    reversibility and block-audit premises are derived from the actual full
    k+1-edge path audit. The observed three-boundary law remains explicit. -/
theorem full_physical_block_clock_sameRow [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow (k + 2) (markovPathWeight (encodedInitial π C) R (k + 1)) = 0)
    (hpath : finitePush (pathLens r 3)
      (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
        markovPathWeight π (rankOneKernel π) 2) (a b : A) :
    SameRow (C * R) a b := by
  have hn := encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1
  apply reversible_physical_clock_sameRow r π hπ hsum C hC hsection R hR k
    (physicalOccupation (encodedInitial π C) R (k + 1))
    (physicalOccupation_nonneg _ R hn hR.1 _)
    (zero_physical_block_audit_occupation_detailedBalance _ R hn hR (k + 1) haudit)
    ?_ (zero_physical_block_audit_endpoint_arrow _ R hn hR (k + 1) haudit) hpath a b
  intro z hz
  have hh := physicalOccupation_covers _ R hn hR.1 k z
  rw [hz] at hh
  exact le_antisymm hh (hn z)

/-- Any positive integer physical block clock: full physical audit preservation
    at the zero-arrow rank-one source excludes identity reflection at EVERY
    positive physical package horizon, including horizons shorter than the block.
    No supplied reversible weight, microstep stationarity or global lumping law. -/
theorem no_full_physical_block_clock_identity_compilation
    [Fintype A] [Fintype Z] {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow (k + 2) (markovPathWeight (encodedInitial π C) R (k + 1)) = 0)
    (hpath : finitePush (pathLens r 3)
      (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
        markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  intro hreflect
  exact hne ((hreflect a b).mp (encoded_sameRow_empirical C R
    (full_physical_block_clock_sameRow r π hπ hsum C hC hsection R hR k
      haudit hpath a b) Q U τ))

/-- Equality to the source audit DERIVES the physical zero premise; the source
    event advances one step while its physical implementation advances k+1. -/
theorem no_preserved_full_physical_block_clock_identity_compilation
    [Fintype A] [Fintype Z] {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow (k + 2) (markovPathWeight (encodedInitial π C) R (k + 1)) =
      finitePathArrow 2 (markovPathWeight π (rankOneKernel π) 1))
    (hpath : finitePush (pathLens r 3)
      (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
        markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  apply no_full_physical_block_clock_identity_compilation r π hπ hsum C hC hsection
    R hR k ?_ hpath a b hne Q U τ
  rw [haudit,rankOne_source_all_arrows_zero π (fun a => (hπ a).le) hsum]

end SPT
