import SPT.AuditCompilationBoundary
import SPT.TwoStepPath

namespace SPT

universe u v
variable {Z : Type u} {A : Type v}

/-- Reversibility turns a lag-two correlation into the squared norm of the
    one-step conditional mean. No spectral theorem is used. -/
theorem reversible_lagTwo_square [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (hDB : DetailedBalance ρ R) (g : Z → ℝ) :
    (∑ x, ρ x * g x * (∑ z, (R ^ 2) x z * g z)) =
      ∑ y, ρ y * (∑ z, R y z * g z)^2 := by
  simp only [pow_two, Matrix.mul_apply]
  calc
    (∑ x, ρ x * g x * (∑ z, (∑ y, R x y * R y z) * g z)) =
        ∑ x, ∑ y, ∑ z, (ρ x * R x y) * g x * (R y z * g z) := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ x, ∑ y, ∑ z, (ρ y * R y x) * g x * (R y z * g z) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      rw [hDB x y]
    _ = ∑ y, ∑ x, ∑ z, (ρ y * R y x) * g x * (R y z * g z) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hf : (∑ x, ρ y * R y x * g x) = ρ y * (∑ x, R y x * g x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hf]
      ring

/-- Matrix form of the diagonal lag-two readout probability. -/
def lagTwoReturnMass [Fintype A] [Fintype Z] [DecidableEq Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (a : A) : ℝ :=
  ∑ x, ρ x * lensMatrix r x a * (R ^ (2 : ℕ) * lensMatrix r : Matrix Z A ℝ) x a

theorem lagTwoReturnMass_square [Fintype A] [Fintype Z] [DecidableEq Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (hDB : DetailedBalance ρ R)
    (a : A) :
    lagTwoReturnMass r ρ R a = ∑ z, ρ z * (R * lensMatrix r) z a ^ 2 := by
  simpa only [lagTwoReturnMass, Matrix.mul_apply] using
    reversible_lagTwo_square ρ R hDB (fun z => lensMatrix r z a)

theorem encodedInitial_readout_mass [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (π : A → ℝ) (C : Matrix A Z ℝ) (hC : Stochastic C)
    (hsection : C * lensMatrix r = 1) (a : A) :
    (∑ z, encodedInitial π C z * lensMatrix r z a) = π a := by
  simp_rw [← encodedInitial_contribution r π C hC.1 hsection]
  rw [← Finset.mul_sum, hC.2, mul_one]

theorem stationary_readout_mean [Fintype Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hDB : DetailedBalance ρ R) (a : A) :
    (∑ z, ρ z * (R * lensMatrix r) z a) =
      ∑ z, ρ z * lensMatrix r z a := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, detailedBalance_stationary hR hDB]

/-- Zero finite weighted variance gives a weighted pointwise identity;
    zero-mass states are retained without division. -/
theorem weighted_variance_zero [Fintype Z] (ρ q : Z → ℝ) (p : ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (htotal : (∑ z, ρ z) = 1)
    (hmean : (∑ z, ρ z * q z) = p) (hsecond : (∑ z, ρ z * q z ^ 2) = p ^ 2)
    (z : Z) : ρ z * q z = ρ z * p := by
  have he : (∑ y, ρ y * (q y - p)^2) = 0 := by
    calc
      _ = (∑ y, ρ y * q y ^ 2) - 2 * p * (∑ y, ρ y * q y) +
          p ^ 2 * (∑ y, ρ y) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = 0 := by rw [hsecond, hmean, htotal]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (hρ y) (sq_nonneg _))).mp he z (Finset.mem_univ z)
  rcases mul_eq_zero.mp hz with hzero | hsquare
  · simp [hzero]
  · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)]

/-- Independent lag-two readout returns at a reversible target force constant
    one-step readout on the initialized support. Global lumpability is absent. -/
theorem reversible_lagTwo_independence_weighted_readout [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R) (hDB : DetailedBalance (encodedInitial π C) R)
    (hlag : ∀ a, lagTwoReturnMass r (encodedInitial π C) R a = π a ^ 2)
    (z : Z) (a : A) :
    encodedInitial π C z * (R * lensMatrix r) z a = encodedInitial π C z * π a := by
  apply weighted_variance_zero (encodedInitial π C) (fun z => (R * lensMatrix r) z a) (π a)
  · exact encodedInitial_nonneg π C hπ hC.1
  · rw [encodedInitial_total π C hC, hsum]
  · rw [stationary_readout_mean r _ R hR hDB, encodedInitial_readout_mass r π C hC hsection]
  · rw [← lagTwoReturnMass_square r _ R hDB, hlag]

/-- Collapse from a weighted readout identity only. Zero target mass is allowed. -/
theorem reversible_weighted_readout_collapses_encoding [Fintype A] [Fintype Z]
    [DecidableEq A] (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hDB : DetailedBalance (encodedInitial π C) R)
    (hweighted : ∀ z a, encodedInitial π C z * (R * lensMatrix r) z a =
      encodedInitial π C z * π a) (a : A) (z : Z) :
    (C * R) a z = encodedInitial π C z := by
  apply mul_left_cancel₀ (hπ a).ne'
  calc
    π a * (C * R) a z = ∑ y, (π a * C a y) * R y z := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y, (encodedInitial π C y * lensMatrix r y a) * R y z := by
      simp_rw [encodedInitial_contribution r π C hC hsection]
    _ = ∑ y, encodedInitial π C z * (R z y * lensMatrix r y a) := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = (encodedInitial π C y * R y z) * lensMatrix r y a := by ring
        _ = _ := by rw [hDB y z]; ring
    _ = encodedInitial π C z * (R * lensMatrix r) z a := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
    _ = encodedInitial π C z * π a := hweighted z a
    _ = π a * encodedInitial π C z := mul_comm _ _

/-- The lag-two diagonal is the actual endpoint observable of the target's
    whole three-state path law. No readout transition law is assumed. -/
theorem lagTwoReturnMass_path [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (a : A) :
    lagTwoReturnMass r ρ R a =
      ∑ w : Fin 3 → Z, markovPathWeight ρ R 2 w *
        lensMatrix r (w 0) a * lensMatrix r (w 2) a := by
  simpa only [lagTwoReturnMass, Matrix.mul_apply] using
    (two_step_path_endpoint_integral ρ R (fun z => lensMatrix r z a)
      (fun z => lensMatrix r z a)).symm

theorem rankOneKernel_idempotent [Fintype A] [DecidableEq A]
    (π : A → ℝ) (hsum : (∑ a, π a) = 1) :
    rankOneKernel π ^ 2 = rankOneKernel π := by
  ext a b
  simp [pow_two, Matrix.mul_apply, rankOneKernel, ← Finset.sum_mul, hsum]

theorem rankOne_lagTwoReturnMass [Fintype A] [DecidableEq A]
    (π : A → ℝ) (hsum : (∑ a, π a) = 1) (a : A) :
    lagTwoReturnMass id π (rankOneKernel π) a = π a ^ 2 := by
  have hid : lensMatrix (id : A → A) = 1 := by
    ext x y
    simp [lensMatrix, Matrix.one_apply]
  simp [lagTwoReturnMass, hid, rankOneKernel_idempotent π hsum,
    Matrix.one_apply, rankOneKernel, pow_two]

/-- Whole observed path agreement at horizon TWO supplies lag-two independence
    directly. An endpoint marginal alone would not supply this premise. -/
theorem observed_two_step_path_rankOne_lagTwo [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (π : A → ℝ)
    (hsum : (∑ a, π a) = 1)
    (hpath : finitePush (pathLens r 3) (markovPathWeight ρ R 2) =
      markovPathWeight π (rankOneKernel π) 2) (a : A) :
    lagTwoReturnMass r ρ R a = π a ^ 2 := by
  rw [lagTwoReturnMass_path]
  calc
    _ = ∑ w : Fin 3 → A,
        finitePush (pathLens r 3) (markovPathWeight ρ R 2) w *
          lensMatrix id (w 0) a * lensMatrix id (w 2) a := by
      have h := finitePush_integral (pathLens r 3) (markovPathWeight ρ R 2)
        (fun w => lensMatrix id (w 0) a * lensMatrix id (w 2) a)
      simpa only [pathLens, lensMatrix, id_eq, mul_assoc] using h.symm
    _ = ∑ w : Fin 3 → A, markovPathWeight π (rankOneKernel π) 2 w *
        lensMatrix id (w 0) a * lensMatrix id (w 2) a := by rw [hpath]
    _ = lagTwoReturnMass id π (rankOneKernel π) a :=
      (lagTwoReturnMass_path id π (rankOneKernel π) a).symm
    _ = π a ^ 2 := rankOne_lagTwoReturnMass π hsum a

/-- Collapse follows from actual path simulation at only the initialized law;
    there is NO global lumpability or canonical point-step premise. -/
theorem zero_full_audit_observed_path_collapses_encoding [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) = 0)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) R 2) =
      markovPathWeight π (rankOneKernel π) 2) (a : A) (z : Z) :
    (C * R) a z = encodedInitial π C z := by
  have hDB := (one_step_pathArrow_zero_iff _ R
    (encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1) hR).mp haudit
  apply reversible_weighted_readout_collapses_encoding r π hπ C hC.1 hsection R hDB
  exact reversible_lagTwo_independence_weighted_readout r π (fun a => (hπ a).le) hsum
    C hC hsection R hR hDB (observed_two_step_path_rankOne_lagTwo r _ R π hsum hpath)

/-- A normalized rank-one source cannot preserve FULL target audit and actual
    observed three-state path law while reflecting identity at ANY positive
    empirical horizon. Randomized encodings and arbitrary finite targets remain
    allowed; global target-state readout compatibility is NOT a premise. -/
theorem no_full_audit_observed_path_identity_compilation [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) = 0)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) R 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  intro hreflect
  apply hne
  apply (hreflect a b).mp
  apply encoded_sameRow_empirical C R ?_ Q U τ
  intro z
  rw [zero_full_audit_observed_path_collapses_encoding r π hπ hsum C hC hsection R hR
    haudit hpath, zero_full_audit_observed_path_collapses_encoding r π hπ hsum C hC
    hsection R hR haudit hpath]

/-- Equality of the actual full audits lands the obstruction without requiring
    the caller to supply a zero target audit independently. -/
theorem no_preserved_full_audit_observed_path_identity_compilation [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) =
      finitePathArrow 2 (markovPathWeight π (rankOneKernel π) 1))
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) R 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  apply no_full_audit_observed_path_identity_compilation r π hπ hsum C hC hsection R hR
    ?_ hpath a b hne Q U τ
  rw [haudit, rankOne_source_all_arrows_zero π (fun a => (hπ a).le) hsum]

/-- Actual path simulation and identity-package reflection force extra full
    target arrow. This is not a stationary cycle-drive conclusion. -/
theorem observed_path_identity_requires_nonzero_full_audit [Fintype A] [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hpath : finitePush (pathLens r 3) (markovPathWeight (encodedInitial π C) R 2) =
      markovPathWeight π (rankOneKernel π) 2)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ)
    (hreflect : ∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) :
    finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) ≠ 0 := by
  intro hz
  exact no_full_audit_observed_path_identity_compilation r π hπ hsum C hC hsection
    R hR hz hpath a b hne Q U τ hreflect

/-- Concrete normalized source, allowing any finite target and randomized
    encoding, with only observed path agreement instead of global lumpability. -/
theorem no_full_audit_observed_path_for_uniform_bool [Fintype Z] [DecidableEq Z]
    {X : Type*} [Fintype X]
    (r : Z → Bool) (C : Matrix Bool Z ℝ) (hC : Stochastic C)
    (hsection : C * lensMatrix r = 1) (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (haudit : finitePathArrow 2
      (markovPathWeight (encodedInitial (fun _ : Bool => (1 : ℝ) / 2) C) R 1) = 0)
    (hpath : finitePush (pathLens r 3)
      (markovPathWeight (encodedInitial (fun _ : Bool => (1 : ℝ) / 2) C) R 2) =
      markovPathWeight (fun _ : Bool => (1 : ℝ) / 2) uniformBoolKernel 2)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  exact no_full_audit_observed_path_identity_compilation r (fun _ : Bool => (1 : ℝ) / 2)
    (by intro b; norm_num) (by simp) C hC hsection R hR haudit hpath
    false true (by decide) Q U τ

end SPT
