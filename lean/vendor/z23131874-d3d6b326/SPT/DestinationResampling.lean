import SPT.ConditionalLiftKL
import SPT.LumpingPath

namespace SPT

open Matrix
universe u v
variable {A : Type u} {Z : Type v}

/-- Canonical randomized encoding with the actual readout-fiber profile. -/
def destinationEncoding [DecidableEq A] (r : Z → A) (k : Z → ℝ) : Matrix A Z ℝ :=
  fun a z => if r z = a then k z else 0

/-- Resample auxiliaries at the DESTINATION, independently of the old
    auxiliary value. This is distinct from the old-state sampledKernel. -/
def destinationKernel (r : Z → A) (k : Z → ℝ) (P : Matrix A A ℝ) : Matrix Z Z ℝ :=
  fun z z' => P (r z) (r z') * k z'

theorem destinationEncoding_stochastic [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) : Stochastic (destinationEncoding r k) := by
  constructor
  · intro a z
    simp only [destinationEncoding]
    split_ifs <;> simp [hn]
  · intro a
    simpa only [destinationEncoding,finitePush,Finset.sum_filter] using hk a

theorem destinationEncoding_section [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) : destinationEncoding r k * lensMatrix r = 1 := by
  apply fiberLift_right_inverse r _ (destinationEncoding_stochastic r k hn hk)
  intro a z hz
  simp [destinationEncoding,hz]

/-- The initialized hidden law is DERIVED from the actual encoding matrix. -/
theorem destination_encoded_initial [Fintype A] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (ρ : A → ℝ) :
    ρ ᵥ* destinationEncoding r k = conditionalLift r k ρ := by
  funext z
  simp [Matrix.vecMul,dotProduct,destinationEncoding,conditionalLift]

theorem destinationKernel_stochastic [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) (hP : Stochastic P) :
    Stochastic (destinationKernel r k P) := by
  constructor
  · intro z z'
    exact mul_nonneg (hP.1 _ _) (hn _)
  · intro z
    exact (conditionalLift_total r k hk (P (r z))).trans (hP.2 (r z))

/-- Global readout intertwining is derived from normalized destination fibers. -/
theorem destinationKernel_readout [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) :
    destinationKernel r k P * lensMatrix r = lensMatrix r * P := by
  ext z a
  have hh := congrFun (conditionalLift_push r k hk (P (r z))) a
  simpa [Matrix.mul_apply,destinationKernel,lensMatrix,finitePush,Finset.sum_filter] using hh

/-- The canonical WHOLE distribution, not only its label, intertwines free
    evolution. Old-register memory has not been silently substituted. -/
theorem destinationEncoding_free [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) :
    destinationEncoding r k * destinationKernel r k P = P * destinationEncoding r k := by
  ext a z'
  have ht (z : Z) :
      destinationEncoding r k a z * destinationKernel r k P z z' =
        (if r z = a then k z else 0) * (P a (r z') * k z') := by
    by_cases hz : r z = a <;> simp [destinationEncoding,destinationKernel,hz]
  simp only [Matrix.mul_apply,ht,← Finset.sum_mul]
  have hh := hk a
  simp only [finitePush,Finset.sum_filter] at hh
  rw [hh,one_mul]
  simp [destinationEncoding]

/-- Actual supported identity canonicalization at ZERO empirical time.
    Zero is an explicit clock in this statement, outside the paper's tau>=1
    contract; this theorem never treats a positive-time step as zero. -/
theorem destination_zero_time_identity_exact [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) :
    let E := (destinationKernel r k P) ^ 0 * lensMatrix r * destinationEncoding r k
    Stochastic E ∧ E * E = E := by
  dsimp
  constructor
  · simpa only [pow_zero,Matrix.one_mul] using
      stochastic_mul (lensMatrix_stochastic r) (destinationEncoding_stochastic r k hn hk)
  · apply matrix_packaging_idempotent_of_retention
    simpa only [pow_zero,Matrix.mul_one] using destinationEncoding_section r k hn hk

theorem destination_zero_time_identity_canonical_return [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) :
    destinationEncoding r k *
      ((destinationKernel r k P) ^ 0 * lensMatrix r * destinationEncoding r k) =
        destinationEncoding r k := by
  simp only [pow_zero,Matrix.one_mul]
  rw [← Matrix.mul_assoc,destinationEncoding_section r k hn hk,Matrix.one_mul]

theorem destination_zero_time_identity_readout_return [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) (P : Matrix A A ℝ) :
    ((destinationKernel r k P) ^ 0 * lensMatrix r * destinationEncoding r k) * lensMatrix r =
      lensMatrix r := by
  simp only [pow_zero,Matrix.one_mul]
  rw [Matrix.mul_assoc,destinationEncoding_section r k hn hk,Matrix.mul_one]

/-- Auxiliary profile of EVERY observation in the full physical record. -/
def destinationPathProfile (k : Z → ℝ) (n : ℕ) (w : Fin n → Z) : ℝ :=
  ∏ i, k (w i)

theorem destinationPathProfile_nonneg (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (n : ℕ) (w : Fin n → Z) : 0 ≤ destinationPathProfile k n w :=
  Finset.prod_nonneg (fun _ _ => hn _)

/-- Reverse the COMPLETE record: its auxiliary factor is unchanged. -/
theorem destinationPathProfile_reverse (k : Z → ℝ) (n : ℕ) (w : Fin n → Z) :
    destinationPathProfile k n (pathReverse n w) = destinationPathProfile k n w := by
  exact Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => k (w i))

/-- Derive the normalized conditional profile on EACH whole source path.
    Every hidden coordinate is actually summed; zero auxiliary weights and
    empty length-zero records are included. -/
theorem destinationPathProfile_fiber_total [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (n : ℕ) (w : Fin n → A) :
    finitePush (pathLens r n) (destinationPathProfile k n) w = 1 := by
  classical
  have ht (v : Fin n → Z) :
      (if pathLens r n v = w then destinationPathProfile k n v else 0) =
        ∏ i : Fin n, (if r (v i) = w i then k (v i) else 0) := by
    by_cases hv : pathLens r n v = w
    · have hi (i : Fin n) : r (v i) = w i := congrFun hv i
      simp [hv,destinationPathProfile,hi]
    · have hi : ∃ i : Fin n, r (v i) ≠ w i := by
        by_contra hn
        apply hv
        funext i
        exact Classical.not_not.mp (fun h => hn ⟨i,h⟩)
      obtain ⟨i,hi⟩ := hi
      rw [if_neg hv]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [finitePush,Finset.sum_filter,ht]
  rw [← Fintype.prod_sum (fun i z => if r z = w i then k z else 0)]
  have hh (i : Fin n) : (∑ z, if r z = w i then k z else 0) = 1 := by
    simpa only [finitePush,Finset.sum_filter] using hk (w i)
  simp_rw [hh]
  simp

/-- Actual initialized physical path products factor through the source path
    with the DERIVED full-record auxiliary profile, including all zeros. -/
theorem destination_path_weight [Fintype A] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (ρ : A → ℝ) (P : Matrix A A ℝ)
    (T : ℕ) (w : Fin (T + 1) → Z) :
    markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T w =
      markovPathWeight ρ P T (pathLens r (T + 1) w) *
        destinationPathProfile k (T + 1) w := by
  rw [destination_encoded_initial]
  simp only [markovPathWeight,conditionalLift,destinationKernel,pathLens,
    destinationPathProfile,Finset.prod_mul_distrib,Fin.prod_univ_succ]
  ring

/-- The whole path law at the source readout is preserved at every horizon. -/
theorem destination_current_path_law [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (ρ : A → ℝ) (P : Matrix A A ℝ) (T : ℕ) :
    finitePush (pathLens r (T + 1))
      (markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T) =
        markovPathWeight ρ P T := by
  have he : markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T =
      conditionalLift (pathLens r (T + 1)) (destinationPathProfile k (T + 1))
        (markovPathWeight ρ P T) := funext (destination_path_weight r k ρ P T)
  rw [he]
  exact conditionalLift_push _ _ (destinationPathProfile_fiber_total r k hk (T + 1)) _

/-- The actual initialized full hidden paths form a probability law whenever
    the declared source is probabilistic. Normalization and nonnegativity are
    derived from the concrete encoding/profile and stochastic physical kernel. -/
theorem destination_path_probability [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (hk : ∀ a, finitePush r k a = 1) (ρ : A → ℝ)
    (hρ : ∀ a, 0 ≤ ρ a) (hsum : (∑ a, ρ a) = 1)
    (P : Matrix A A ℝ) (hP : Stochastic P) (T : ℕ) :
    (∀ w, 0 ≤ markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T w) ∧
      (∑ w, markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T w) = 1 := by
  have hR := destinationKernel_stochastic r k hn hk P hP
  constructor
  · rw [destination_encoded_initial]
    exact markovPathWeight_nonneg _ _ T (conditionalLift_nonneg r k ρ hn hρ) hR.1
  · rw [markovPathWeight_total _ _ hR,destination_encoded_initial,conditionalLift_total r k hk,hsum]

/-- FULL hidden physical free-path entropy is exactly preserved, not only
    an observed entropy inequality. Every finite/singular branch is included;
    no stationarity, bidirectedness or strictly positive auxiliary assumption.
    Probability interpretation uses nonnegative rho/k and stochastic P. -/
theorem destination_full_path_arrow [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (ρ : A → ℝ) (P : Matrix A A ℝ) (T : ℕ) :
    finitePathArrow (T + 1)
      (markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T) =
        finitePathArrow (T + 1) (markovPathWeight ρ P T) := by
  have he : markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T =
      conditionalLift (pathLens r (T + 1)) (destinationPathProfile k (T + 1))
        (markovPathWeight ρ P T) := funext (destination_path_weight r k ρ P T)
  have hr :
      markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k P) T ∘
        pathReverse (T + 1) =
      conditionalLift (pathLens r (T + 1)) (destinationPathProfile k (T + 1))
        (markovPathWeight ρ P T ∘ pathReverse (T + 1)) := by
    funext w
    simp only [Function.comp_apply,destination_path_weight,
      destinationPathProfile_reverse,pathLens_reverse,conditionalLift]
  unfold finitePathArrow
  rw [hr,he]
  exact finiteKL_conditionalLift _ _ (destinationPathProfile_fiber_total r k hk (T + 1)) _ _

/-- Remove every zero auxiliary state. Nonnegative profiles make these exactly
    the strictly positive active states in the written construction. -/
def ActiveDestination (k : Z → ℝ) := {z : Z // k z ≠ 0}

noncomputable instance activeDestinationFintype [Fintype Z] (k : Z → ℝ) :
    Fintype (ActiveDestination k) := by
  classical
  unfold ActiveDestination
  infer_instance

noncomputable instance activeDestinationDecidableEq (k : Z → ℝ) :
    DecidableEq (ActiveDestination k) := Classical.decEq _

/-- Remove exactly zero profile weights in an arbitrary actual observable
    integral. This supplies active-carrier coordinate marginalization. -/
theorem destination_active_weighted_sum [Fintype Z] (k : Z → ℝ) (F : Z → ℝ) :
    (∑ z : ActiveDestination k, k z.val * F z.val) = ∑ z, k z * F z := by
  classical
  have hz : (∑ z : {z : Z // ¬ k z ≠ 0}, k z.val * F z.val) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    simp [Classical.not_not.mp z.property]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun z => k z ≠ 0) (fun z => k z * F z)
  rw [hz,add_zero] at hh
  exact hh

/-- Removing ZERO weights preserves every actual conditional fiber sum. -/
theorem destination_active_fiber_total [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1) (a : A) :
    finitePush (fun z : ActiveDestination k => r z.val) (fun z => k z.val) a = 1 := by
  classical
  let f : Z → ℝ := fun z => if r z = a then k z else 0
  have hz : (∑ z : {z : Z // ¬ k z ≠ 0}, f z.val) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    have hh : k z.val = 0 := Classical.not_not.mp z.property
    simp [f,hh]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun z => k z ≠ 0) f
  rw [hz,add_zero] at hh
  have ht := hk a
  simp only [finitePush,Finset.sum_filter] at ht ⊢
  exact hh.trans ht

theorem destination_active_profile_positive (k : Z → ℝ) (hn : ∀ z, 0 ≤ k z)
    (z : ActiveDestination k) : 0 < k z.val :=
  lt_of_le_of_ne (hn _) (Ne.symm z.property)

/-- Every source label has an actual active state; zero removal cannot erase
    an input fiber or manufacture a probability law on an empty carrier. -/
theorem destination_active_readout_surjective [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1) :
    Function.Surjective (fun z : ActiveDestination k => r z.val) := by
  intro a
  obtain ⟨z,hz,hkz⟩ := normalized_fiber_has_nonzero r k hk a
  exact ⟨⟨z,hkz⟩,hz⟩

/-- The ACTUAL active-carrier physical kernel has the same full free path
    entropy at every horizon. Its fiber normalization is derived above. -/
theorem destination_active_full_path_arrow [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (ρ : A → ℝ) (P : Matrix A A ℝ) (T : ℕ) :
    finitePathArrow (T + 1)
      (markovPathWeight
        (ρ ᵥ* destinationEncoding (fun z : ActiveDestination k => r z.val) (fun z => k z.val))
        (destinationKernel (fun z : ActiveDestination k => r z.val) (fun z => k z.val) P) T) =
      finitePathArrow (T + 1) (markovPathWeight ρ P T) :=
  destination_full_path_arrow _ _ (destination_active_fiber_total r k hk) ρ P T

end SPT
