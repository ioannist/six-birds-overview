import SPT.ReversiblePowerNull

namespace SPT

open Matrix

universe u v
variable {A : Type u} {Z : Type v}

/-- Positive source weights and a nonnegative faithful encoding cannot put an
    input row outside the support of its actual mixed initialization. -/
theorem encodedInitial_zero_encoding [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z) (hsection : C * lensMatrix r = 1)
    (a : A) (z : Z) (hz : encodedInitial π C z = 0) : C a z = 0 := by
  have hc := encodedInitial_contribution r π C hC hsection a z
  rw [hz, zero_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (hπ a).ne'

/-- Equal encoded rows after a positive power of a reversible physical kernel
    were already equal after its FIRST physical step. The reversible weight may
    differ from the initialization and vanish outside its support. -/
theorem reversible_encoded_power_sameRow [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hDB : DetailedBalance w R) (hcover : ∀ z, w z = 0 → encodedInitial π C z = 0)
    (n : ℕ) (a b : A) (heq : SameRow (C * R ^ (n + 1)) a b) :
    SameRow (C * R) a b := by
  let d : Z → ℝ := fun z => C a z - C b z
  have hsupport : ∀ z, w z = 0 → d z = 0 := by
    intro z hz
    simp only [d, encodedInitial_zero_encoding r π hπ C hC hsection a z (hcover z hz),
      encodedInitial_zero_encoding r π hπ C hC hsection b z (hcover z hz), sub_self]
  have hnull : d ᵥ* R ^ (n + 1) = 0 := by
    funext z
    change (∑ y, (C a y - C b y) * (R ^ (n + 1)) y z) = 0
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (heq z)
  have hfirst := reversible_row_power_null w d R hw hDB hsupport n hnull
  intro z
  apply sub_eq_zero.mp
  have hz := congrFun hfirst z
  simpa only [d, Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib,
    Matrix.mul_apply, Pi.zero_apply] using hz

/-- A block clock cannot postpone the loss needed by the rank-one-source
    obstruction when the PHYSICAL kernel is reversible on a covering weight.
    Block audits alone do not establish that physical reversibility premise. -/
theorem reversible_physical_clock_sameRow [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (hDB : DetailedBalance w R)
    (hcover : ∀ z, w z = 0 → encodedInitial π C z = 0)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 1) = 0)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
      markovPathWeight π (rankOneKernel π) 2) (a b : A) :
    SameRow (C * R) a b := by
  apply reversible_encoded_power_sameRow r π hπ C hC.1 hsection R w hw hDB hcover k a b
  intro z
  rw [zero_full_audit_observed_path_collapses_encoding r π hπ hsum C hC hsection
    (R ^ (k + 1)) (stochastic_pow hR _) haudit hpath,
    zero_full_audit_observed_path_collapses_encoding r π hπ hsum C hC hsection
    (R ^ (k + 1)) (stochastic_pow hR _) haudit hpath]

/-- Consequently ANY positive physical empirical horizon fails to reflect
    identity, even when the simulated source clock is an arbitrary larger block.
    Matrices Q/U are unrestricted, including supported stochastic prototypes. -/
theorem no_reversible_physical_clock_identity_compilation [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (hDB : DetailedBalance w R)
    (hcover : ∀ z, w z = 0 → encodedInitial π C z = 0)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 1) = 0)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  intro hreflect
  exact hne ((hreflect a b).mp (encoded_sameRow_empirical C R
    (reversible_physical_clock_sameRow r π hπ hsum C hC hsection R hR k w hw hDB
      hcover haudit hpath a b) Q U τ))

/-- The initialization-reversible instance DERIVES the block audit from actual
    physical detailed balance. The block clock can be any positive integer. -/
theorem no_initialized_reversible_clock_identity_compilation [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (hDB : DetailedBalance (encodedInitial π C) R)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  apply no_reversible_physical_clock_identity_compilation r π hπ hsum C hC hsection
    R hR k (encodedInitial π C) (encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1)
    hDB (fun _ hz => hz) ?_ hpath a b hne Q U τ
  exact detailedBalance_pathArrow_zero _ _
    (encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1) (stochastic_pow hR _)
    (detailedBalance_pow _ R hDB _) 1

/-- A zero actual PHYSICAL one-step audit supplies reversibility and excludes
    identity reflection at all positive physical horizons, despite any block
    clock used for the observed three-state source simulation. -/
theorem no_zero_physical_audit_clock_identity_compilation [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (k : ℕ)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) = 0)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) (R ^ (k + 1)) 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  apply no_initialized_reversible_clock_identity_compilation r π hπ hsum C hC hsection
    R hR k ?_ hpath a b hne Q U τ
  exact (one_step_pathArrow_zero_iff _ R
    (encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1) hR).mp haudit

end SPT
