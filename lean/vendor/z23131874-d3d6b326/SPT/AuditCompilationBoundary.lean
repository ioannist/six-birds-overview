import SPT.CompilationBoundary
import SPT.AuditBoundary

namespace SPT

universe u v w
variable {A : Type u} {Z : Type v} {X : Type w}

/-- The genuine initial target law induced by a possibly RANDOMIZED encoding. -/
def encodedInitial [Fintype A] (π : A → ℝ) (C : Matrix A Z ℝ) : Z → ℝ :=
  fun z => ∑ a, π a * C a z

def rankOneKernel (π : A → ℝ) : Matrix A A ℝ := fun _ a => π a

theorem rankOneKernel_stochastic [Fintype A] (π : A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (hsum : (∑ a, π a) = 1) : Stochastic (rankOneKernel π) :=
  ⟨fun _ a => hπ a, fun _ => hsum⟩

theorem rankOneKernel_detailedBalance (π : A → ℝ) : DetailedBalance π (rankOneKernel π) := by
  intro a b
  exact mul_comm _ _

theorem rankOne_source_all_arrows_zero [Fintype A] (π : A → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (hsum : (∑ a, π a) = 1) (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight π (rankOneKernel π) T) = 0 :=
  detailedBalance_pathArrow_zero _ _ hπ (rankOneKernel_stochastic π hπ hsum)
    (rankOneKernel_detailedBalance π) T

theorem encodedInitial_nonneg [Fintype A] (π : A → ℝ) (C : Matrix A Z ℝ)
    (hπ : ∀ a, 0 ≤ π a) (hC : ∀ a z, 0 ≤ C a z) (z : Z) :
    0 ≤ encodedInitial π C z := Finset.sum_nonneg (fun a _ => mul_nonneg (hπ a) (hC a z))

theorem encodedInitial_total [Fintype A] [Fintype Z]
    (π : A → ℝ) (C : Matrix A Z ℝ) (hC : Stochastic C) :
    (∑ z, encodedInitial π C z) = ∑ a, π a := by
  unfold encodedInitial
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hC.2, mul_one]

/-- Nonnegative stochastic sections have actual fiber support. This converse
    prevents replacing readout-faithful encoding with a vacuous common law. -/
theorem nonnegative_section_fiber_support [Fintype Z] [DecidableEq A]
    (r : Z → A) (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z)
    (hsection : C * lensMatrix r = 1) (a : A) (z : Z) (hne : r z ≠ a) : C a z = 0 := by
  have ha : a ≠ r z := Ne.symm hne
  have hsum : (∑ y, C a y * lensMatrix r y (r z)) = 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply_ne ha] using
      congrArg (fun M : Matrix A A ℝ => M a (r z)) hsection
  have hn (y : Z) : 0 ≤ C a y * lensMatrix r y (r z) := by
    apply mul_nonneg (hC a y)
    unfold lensMatrix
    split_ifs <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hn y)).mp hsum z (Finset.mem_univ z)
  simpa only [lensMatrix, if_true, mul_one] using hz

/-- Orthogonal encoding fibers identify each contribution to the target law. -/
theorem encodedInitial_fiber [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (π : A → ℝ) (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z)
    (hsection : C * lensMatrix r = 1) (z : Z) :
    encodedInitial π C z = π (r z) * C (r z) z := by
  unfold encodedInitial
  rw [Finset.sum_eq_single (r z)]
  · intro a _ ha
    rw [nonnegative_section_fiber_support r C hC hsection a z (Ne.symm ha), mul_zero]
  · simp

theorem encodedInitial_contribution [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (π : A → ℝ) (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z)
    (hsection : C * lensMatrix r = 1) (a : A) (z : Z) :
    π a * C a z = encodedInitial π C z * lensMatrix r z a := by
  by_cases hz : r z = a
  · rw [encodedInitial_fiber r π C hC hsection, hz]
    simp [lensMatrix, hz]
  · rw [nonnegative_section_fiber_support r C hC hsection a z hz]
    simp [lensMatrix, hz]

/-- Universal hinge: a reversible target that globally reads out a rank-one
    source identifies ALL encoded input laws after one step. Hidden coordinates
    and stochastic encodings are allowed. No canonical point-step law is used. -/
theorem reversible_rankOne_readout_collapses_encoding [Fintype A] [Fintype Z]
    [DecidableEq A] (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : ∀ a z, 0 ≤ C a z) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ)
    (hlump : R * lensMatrix r = lensMatrix r * rankOneKernel π)
    (hDB : DetailedBalance (encodedInitial π C) R) (a : A) (z : Z) :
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
    _ = encodedInitial π C z * (lensMatrix r * rankOneKernel π) z a := by rw [hlump]
    _ = π a * encodedInitial π C z := by simp [Matrix.mul_apply, lensMatrix, rankOneKernel, mul_comm]

/-- A zero FULL one-step target audit supplies the detailed-balance premise
    through the actual Markov-law KL theorem, not an assumed audit classifier. -/
theorem zero_full_rankOne_audit_collapses_encoding [Fintype A] [Fintype Z]
    [DecidableEq A] (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hlump : R * lensMatrix r = lensMatrix r * rankOneKernel π)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) = 0)
    (a : A) (z : Z) : (C * R) a z = encodedInitial π C z := by
  apply reversible_rankOne_readout_collapses_encoding r π hπ C hC.1 hsection R hlump
  exact (one_step_pathArrow_zero_iff _ R
    (encodedInitial_nonneg π C (fun a => (hπ a).le) hC.1) hR).mp haudit

/-- Once law encoding has lost a distinction, every later matrix operation
    preserves the loss. The positive horizon is explicit. -/
theorem encoded_sameRow_empirical [Fintype Z] [Fintype X] [DecidableEq Z]
    (C : Matrix A Z ℝ) (R : Matrix Z Z ℝ) {a b : A} (h : SameRow (C * R) a b)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    SameRow (C * (R ^ (τ + 1) * Q * U)) a b := by
  rw [pow_succ']
  have hh := sameRow_mul U (sameRow_mul Q (sameRow_mul (R ^ τ) h))
  simpa only [Matrix.mul_assoc] using hh

/-- No finite target with global current readout, a stochastic encoding section,
    and preserved zero FULL audit can reflect identity packaging on a rank-one
    source with two distinct states. The lens/lift can be completely arbitrary. -/
theorem no_full_audit_identity_compilation [Fintype A] [Fintype Z] [Fintype X]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hlump : R * lensMatrix r = lensMatrix r * rankOneKernel π)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) = 0)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  intro hreflect
  apply hne
  apply (hreflect a b).mp
  apply encoded_sameRow_empirical C R ?_ Q U τ
  intro z
  rw [zero_full_rankOne_audit_collapses_encoding r π hπ C hC hsection R hR hlump haudit,
    zero_full_rankOne_audit_collapses_encoding r π hπ C hC hsection R hR hlump haudit]

/-- An equality of the two actual FULL Markov path audits lands the obstruction
    directly, with normalized source weights and no substituted audit law. -/
theorem no_preserved_full_audit_identity_compilation [Fintype A] [Fintype Z] [Fintype X]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : (∑ a, π a) = 1)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hlump : R * lensMatrix r = lensMatrix r * rankOneKernel π)
    (haudit : finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) =
      finitePathArrow 2 (markovPathWeight π (rankOneKernel π) 1))
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  apply no_full_audit_identity_compilation r π hπ C hC hsection R hR hlump ?_ a b hne Q U τ
  rw [haudit, rankOne_source_all_arrows_zero π (fun a => (hπ a).le) hsum]

/-- Conversely, retaining the actual identity-package distinction forces a
    nonzero full target audit. This need not be a stationary drive certificate:
    prepared hidden-register boundary mass may supply the extra arrow. -/
theorem identity_compilation_requires_nonzero_full_audit [Fintype A] [Fintype Z] [Fintype X]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (π : A → ℝ) (hπ : ∀ a, 0 < π a)
    (C : Matrix A Z ℝ) (hC : Stochastic C) (hsection : C * lensMatrix r = 1)
    (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hlump : R * lensMatrix r = lensMatrix r * rankOneKernel π)
    (a b : A) (hne : a ≠ b) (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ)
    (hreflect : ∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) :
    finitePathArrow 2 (markovPathWeight (encodedInitial π C) R 1) ≠ 0 := by
  intro hz
  exact no_full_audit_identity_compilation r π hπ C hC hsection R hR hlump hz
    a b hne Q U τ hreflect

/-- The counterexample source has normalized uniform mass and zero path arrow
    at every horizon. This lands the universal obstruction at an actual source. -/
theorem uniform_bool_source_all_arrows_zero (T : ℕ) :
    finitePathArrow (T + 1)
      (markovPathWeight (fun _ : Bool => (1 : ℝ) / 2) uniformBoolKernel T) = 0 :=
  detailedBalance_pathArrow_zero _ _ (by intro b; norm_num)
    uniformBoolKernel_stochastic uniformBoolKernel_detailedBalance T

theorem no_full_audit_compilation_for_uniform_bool [Fintype Z] [Fintype X] [DecidableEq Z]
    (r : Z → Bool) (C : Matrix Bool Z ℝ) (hC : Stochastic C)
    (hsection : C * lensMatrix r = 1) (R : Matrix Z Z ℝ) (hR : Stochastic R)
    (hlump : R * lensMatrix r = lensMatrix r * uniformBoolKernel)
    (haudit : finitePathArrow 2
      (markovPathWeight (encodedInitial (fun _ : Bool => (1 : ℝ) / 2) C) R 1) = 0)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ (∀ x y, SameRow (C * (R ^ (τ + 1) * Q * U)) x y ↔ x = y) := by
  exact no_full_audit_identity_compilation r (fun _ : Bool => (1 : ℝ) / 2)
    (by intro b; norm_num) C hC hsection R hR hlump haudit
    false true (by decide) Q U τ

end SPT
