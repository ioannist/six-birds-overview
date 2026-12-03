import ConditioningClosure.Residual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecificLimits.Basic

namespace ConditioningClosure

open LadderCompose

universe u v

/-- Dynamics observed at a reached lens. -/
def aggregatedKernel
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X) : StochasticKernel Z X :=
  StochasticKernel.comp A f.stochasticKernel

/-- The completion `A Q_f U_f` in the frozen row-vector convention. -/
def completionKernel
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X)
    (U : BlockLift Z X f) : StochasticKernel Z Z :=
  StochasticKernel.comp (aggregatedKernel A f) U.kernel

/-- Reconstruction preserves the distance between any two signed macro rows. -/
theorem rowDistance_reconstruct
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    {f : ReachedLens Z X}
    (U : BlockLift Z X f) (r s : Row X) :
    rowDistance (U.reconstruct r) (U.reconstruct s) = rowDistance r s := by
  unfold rowDistance BlockLift.reconstruct
  rw [← rowMul_subRow]
  exact U.tv_isometry (subRow r s)

/-- Every pairwise row distance of the completion equals the corresponding
aggregated row distance. This is the pointwise form of prototype independence. -/
theorem completion_rowDistance_eq_aggregated
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X)
    (U : BlockLift Z X f) (z z' : Z) :
    rowDistance ((completionKernel A f U).val z)
      ((completionKernel A f U).val z') =
    rowDistance ((aggregatedKernel A f).val z)
      ((aggregatedKernel A f).val z') := by
  exact rowDistance_reconstruct U
    ((aggregatedKernel A f).val z) ((aggregatedKernel A f).val z')

/-- A declared upper bound on the Dobrushin row diameter. -/
def ContractionCoefficientBound
    {α : Type u} {β : Type v} [Fintype β]
    (K : StochasticKernel α β) (c : Rat) : Prop :=
  ∀ x y, rowDistance (K.val x) (K.val y) ≤ c

/-- The row-diameter upper-bound predicate is computably decidable on a
finite source carrier. -/
instance contractionCoefficientBoundDecidable
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [Fintype β]
    (K : StochasticKernel α β) (c : Rat) :
    Decidable (ContractionCoefficientBound K c) := by
  unfold ContractionCoefficientBound
  infer_instance

/-- Proof-carrying exact finite row diameter. -/
structure ExactContractionCoefficient
    {α : Type u} {β : Type v} [Fintype β]
    (K : StochasticKernel α β) (c : Rat) where
  upper : ContractionCoefficientBound K c
  left : α
  right : α
  attains : rowDistance (K.val left) (K.val right) = c

/-- An exact stochastic row-diameter coefficient is nonnegative. -/
theorem exactContractionCoefficient_nonnegative
    {α : Type u} {β : Type v} [Fintype β]
    (K : StochasticKernel α β) (c : Rat)
    (cert : ExactContractionCoefficient K c) : 0 ≤ c := by
  rw [← cert.attains]
  exact rowDistance_nonnegative _ _

/-- An exact stochastic row-diameter coefficient is at most one. -/
theorem exactContractionCoefficient_le_one
    {α : Type u} {β : Type v} [Fintype β]
    (K : StochasticKernel α β) (c : Rat)
    (cert : ExactContractionCoefficient K c) : c ≤ 1 := by
  let leftRow : ProbabilityRow β :=
    ⟨K.val cert.left, K.nonnegative cert.left, K.row_mass_one cert.left⟩
  let rightRow : ProbabilityRow β :=
    ⟨K.val cert.right, K.nonnegative cert.right, K.row_mass_one cert.right⟩
  rw [← cert.attains]
  simpa [leftRow, rightRow] using
    rowDistance_probability_le_one leftRow rightRow

/-- Exact pairwise row diameter is invariant under every valid block lift. -/
def liftExactContractionCoefficient
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X)
    (U : BlockLift Z X f) (c : Rat)
    (cert : ExactContractionCoefficient (aggregatedKernel A f) c) :
    ExactContractionCoefficient (completionKernel A f U) c where
  upper := by
    intro z z'
    rw [completion_rowDistance_eq_aggregated A f U z z']
    exact cert.upper z z'
  left := cert.left
  right := cert.right
  attains := by
    rw [completion_rowDistance_eq_aggregated A f U cert.left cert.right]
    exact cert.attains

/-- CC-T1A: stable public name for exact prototype independence. -/
theorem CC_T1A_prototype_independent_contraction_coefficient
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X)
    (U : BlockLift Z X f) (c : Rat)
    (cert : ExactContractionCoefficient (aggregatedKernel A f) c) :
    ContractionCoefficientBound (completionKernel A f U) c ∧
      rowDistance ((completionKernel A f U).val cert.left)
        ((completionKernel A f U).val cert.right) = c := by
  let lifted := liftExactContractionCoefficient A f U c cert
  exact ⟨lifted.upper, lifted.attains⟩

/-- Ordinary same-fiber lumpability is bounded by every all-pairs row-diameter
bound for the aggregated kernel. -/
theorem ordinaryLumpabilityBound_of_contractionCoefficientBound
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X) (c : Rat)
    (h : ContractionCoefficientBound (aggregatedKernel A f) c) :
    FiberDiameterBound f (aggregatedKernel A f).val c := by
  intro z z' hsame
  exact h z z'

/-- CC-T1B: relational formalization of `L_f(A) ≤ λ(AQ_fU_f)`. -/
theorem CC_T1B_lumpability_le_contraction_coefficient
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (A : StochasticKernel Z Z) (f : ReachedLens Z X)
    (U : BlockLift Z X f) (c : Rat)
    (h : ContractionCoefficientBound (completionKernel A f U) c) :
    FiberDiameterBound f (aggregatedKernel A f).val c := by
  intro z z' hsame
  change rowDistance ((aggregatedKernel A f).val z)
    ((aggregatedKernel A f).val z') ≤ c
  rw [← completion_rowDistance_eq_aggregated A f U z z']
  exact h z z'

/-- Contraction of every pair of probability rows. This is the exact semantic
form consumed by the residual-geometry theorems. -/
def ProbabilityContractionBound
    {α : Type u} [Fintype α]
    (E : StochasticKernel α α) (c : Rat) : Prop :=
  ∀ μ ν : ProbabilityRow α,
    rowDistance (rowMul μ.val E.val) (rowMul ν.val E.val) ≤
      c * rowDistance μ.val ν.val

/-- Zero-total signed-row version of the Dobrushin contraction theorem. -/
def ZeroTotalContractionBound
    {α : Type u} [Fintype α]
    (E : StochasticKernel α α) (c : Rat) : Prop :=
  ∀ e : Row α, ZeroTotal e → tv (rowMul e E.val) ≤ tv e * c

/-- Difference of probability rows has zero total signed mass. -/
theorem probabilityDifference_zeroTotal
    {α : Type u} [Fintype α]
    (μ ν : ProbabilityRow α) : ZeroTotal (subRow μ.val ν.val) := by
  classical
  unfold ZeroTotal rowMass subRow
  rw [Finset.sum_sub_distrib]
  change rowMass μ.val - rowMass ν.val = 0
  rw [μ.mass_one, ν.mass_one]
  simp

/-- A zero-total contraction bound implies contraction of probability rows. -/
theorem probabilityContraction_of_zeroTotal
    {α : Type u} [Fintype α]
    (E : StochasticKernel α α) (c : Rat)
    (h : ZeroTotalContractionBound E c) : ProbabilityContractionBound E c := by
  intro μ ν
  have hz := probabilityDifference_zeroTotal μ ν
  have hc := h (subRow μ.val ν.val) hz
  rw [rowMul_subRow] at hc
  simpa [rowDistance, mul_comm] using hc

/-- Strict contraction certificate in the frozen TV normalization. The
`contracts` field is the finite Dobrushin theorem made explicit as a proof
object; Paper 4's transport-completeness machinery can construct it. -/
structure ContractiveCompletion
    {α : Type u} [Fintype α]
    (E : StochasticKernel α α) where
  coefficient : Rat
  nonnegative : 0 ≤ coefficient
  strict : coefficient < 1
  boundsRows : ContractionCoefficientBound E coefficient
  contracts : ProbabilityContractionBound E coefficient

/-- The oriented package condition number attached to a contraction certificate. -/
def packageConditionNumber (c : Rat) : Rat := 1 / (1 - c)

end ConditioningClosure

namespace ConditioningClosure

open LadderCompose

universe u

variable {α : Type u} [Fintype α]

/-- The basic residual triangle with one contractive action inserted. This is
prior to dividing by `1-c`, so it is valid in the Mathlib-free rational core. -/
theorem residual_pair_preconditioned
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) :
    rowDistance μ.val ν.val ≤
      residual μ E + C.coefficient * rowDistance μ.val ν.val + residual ν E := by
  calc
    rowDistance μ.val ν.val
        ≤ rowDistance μ.val (rowMul μ.val E.val) +
          rowDistance (rowMul μ.val E.val) ν.val :=
      rowDistance_triangle _ _ _
    _ ≤ rowDistance μ.val (rowMul μ.val E.val) +
          (rowDistance (rowMul μ.val E.val) (rowMul ν.val E.val) +
           rowDistance (rowMul ν.val E.val) ν.val) := by
      apply add_le_add_right
      exact rowDistance_triangle (rowMul μ.val E.val)
        (rowMul ν.val E.val) ν.val
    _ = residual μ E +
          rowDistance (rowMul μ.val E.val) (rowMul ν.val E.val) +
          residual ν E := by
      rw [rowDistance_symm (rowMul ν.val E.val) ν.val]
      simp [residual, add_assoc]
    _ ≤ residual μ E + C.coefficient * rowDistance μ.val ν.val + residual ν E := by
      gcongr
      exact C.contracts μ ν

/-- Rearranged two-residual bound in denominator-free form. -/
theorem one_sub_coefficient_mul_distance_le_residuals
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) :
    (1 - C.coefficient) * rowDistance μ.val ν.val ≤ residual μ E + residual ν E := by
  have h := residual_pair_preconditioned E C μ ν
  have hsub : rowDistance μ.val ν.val -
      C.coefficient * rowDistance μ.val ν.val ≤ residual μ E + residual ν E := by
    apply (sub_le_iff_le_add).2
    simpa [add_assoc, add_left_comm, add_comm] using h
  simpa [sub_mul] using hsub

/-- CC-T2A, denominator-free residual-to-fixed-point geometry. -/
theorem approxFixed_distance_to_fixed_scaled
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ π : ProbabilityRow α) (hπ : ExactFixed E π) :
    (1 - C.coefficient) * rowDistance μ.val π.val ≤ residual μ E := by
  have h := one_sub_coefficient_mul_distance_le_residuals E C μ π
  rw [residual_eq_zero_of_exactFixed E π hπ] at h
  simpa using h

/-- CC-T2B, denominator-free approximate-object diameter theorem. -/
theorem approxFixed_diameter_scaled
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed E μ η) (hν : ApproxFixed E ν η) :
    (1 - C.coefficient) * rowDistance μ.val ν.val ≤ η + η := by
  exact le_trans (one_sub_coefficient_mul_distance_le_residuals E C μ ν)
    (add_le_add hμ hν)

/-- Two exact fixed probability rows of a strict contraction have zero TV
separation. Extensional equality is the standard finite-TV metric corollary. -/
theorem exactFixed_zero_distance_of_contractive
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α)
    (hμ : ExactFixed E μ) (hν : ExactFixed E ν) :
    rowDistance μ.val ν.val = 0 := by
  have h := one_sub_coefficient_mul_distance_le_residuals E C μ ν
  rw [residual_eq_zero_of_exactFixed E μ hμ,
      residual_eq_zero_of_exactFixed E ν hν] at h
  have hnonneg : 0 ≤ rowDistance μ.val ν.val := rowDistance_nonnegative _ _
  by_contra hne
  have hdpos : 0 < rowDistance μ.val ν.val :=
    lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hcpos : 0 < 1 - C.coefficient := sub_pos.mpr C.strict
  have hprod : 0 < (1 - C.coefficient) * rowDistance μ.val ν.val :=
    mul_pos hcpos hdpos
  have hle : (1 - C.coefficient) * rowDistance μ.val ν.val ≤ 0 := by
    simpa using h
  exact (not_lt_of_ge hle) hprod

/-- The positive denominator used by every displayed conditioning bound. -/
theorem contractive_gap_positive
    (E : StochasticKernel α α) (C : ContractiveCompletion E) :
    0 < 1 - C.coefficient :=
  sub_pos.mpr C.strict

/-- Exact divided form of the two-residual conditioning estimate. -/
theorem distance_le_residuals_div_gap
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) :
    rowDistance μ.val ν.val ≤
      (residual μ E + residual ν E) / (1 - C.coefficient) := by
  apply (le_div_iff₀ (contractive_gap_positive E C)).2
  simpa [mul_comm] using
    one_sub_coefficient_mul_distance_le_residuals E C μ ν

/-- Exact divided distance-to-fixed-point estimate. -/
theorem distance_to_fixed_le_residual_div_gap
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ π : ProbabilityRow α) (hπ : ExactFixed E π) :
    rowDistance μ.val π.val ≤ residual μ E / (1 - C.coefficient) := by
  apply (le_div_iff₀ (contractive_gap_positive E C)).2
  simpa [mul_comm] using approxFixed_distance_to_fixed_scaled E C μ π hπ

/-- Exact divided approximate-fixed-set diameter estimate. -/
theorem approxFixed_diameter_div_gap
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed E μ η) (hν : ApproxFixed E ν η) :
    rowDistance μ.val ν.val ≤ (2 * η) / (1 - C.coefficient) := by
  apply (le_div_iff₀ (contractive_gap_positive E C)).2
  have h := approxFixed_diameter_scaled E C μ ν η hμ hν
  nlinarith

/-- Strict contraction gives uniqueness as equality of probability rows. -/
theorem exactFixed_unique_of_contractive
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α)
    (hμ : ExactFixed E μ) (hν : ExactFixed E ν) : μ = ν := by
  exact probabilityRow_ext μ ν <|
    (rowDistance_eq_zero_iff μ.val ν.val).mp
      (exactFixed_zero_distance_of_contractive E C μ ν hμ hν)

/-- Iterated row action in chronological kernel order. -/
def rowActionIterate (E : StochasticKernel α α) : Nat → ProbabilityRow α → Row α
  | 0, μ => μ.val
  | n + 1, μ => rowMul (rowActionIterate E n μ) E.val

@[simp] theorem rowActionIterate_zero
    (E : StochasticKernel α α) (μ : ProbabilityRow α) :
    rowActionIterate E 0 μ = μ.val := rfl

/-- Kernel action preserves the probability-row laws. -/
def probabilityRowMul
    (μ : ProbabilityRow α) (E : StochasticKernel α α) : ProbabilityRow α where
  val := rowMul μ.val E.val
  nonnegative := by
    intro y
    exact Finset.sum_nonneg (fun x _ =>
      mul_nonneg (μ.nonnegative x) (E.nonnegative x y))
  mass_one := by
    rw [StochasticKernel.rowMass_rowMul]
    exact μ.mass_one

/-- Every iterate of a probability row is again a probability row. -/
def probabilityRowActionIterate
    (E : StochasticKernel α α) : Nat → ProbabilityRow α → ProbabilityRow α
  | 0, μ => μ
  | n + 1, μ =>
      probabilityRowMul (probabilityRowActionIterate E n μ) E

@[simp] theorem probabilityRowActionIterate_val
    (E : StochasticKernel α α) (n : Nat) (μ : ProbabilityRow α) :
    (probabilityRowActionIterate E n μ).val = rowActionIterate E n μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [probabilityRowActionIterate, probabilityRowMul,
        rowActionIterate, ih]

/-- Geometric contraction at every finite horizon. -/
theorem rowActionIterate_contraction
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (n : Nat) (μ ν : ProbabilityRow α) :
    rowDistance (rowActionIterate E n μ) (rowActionIterate E n ν) ≤
      C.coefficient ^ n * rowDistance μ.val ν.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show rowActionIterate E (n + 1) μ =
          rowMul (probabilityRowActionIterate E n μ).val E.val by
            simp [rowActionIterate],
        show rowActionIterate E (n + 1) ν =
          rowMul (probabilityRowActionIterate E n ν).val E.val by
            simp [rowActionIterate]]
      calc
        rowDistance
            (rowMul (probabilityRowActionIterate E n μ).val E.val)
            (rowMul (probabilityRowActionIterate E n ν).val E.val)
            ≤ C.coefficient * rowDistance
                (probabilityRowActionIterate E n μ).val
                (probabilityRowActionIterate E n ν).val :=
              C.contracts _ _
        _ ≤ C.coefficient *
              (C.coefficient ^ n * rowDistance μ.val ν.val) := by
              gcongr
              · exact C.nonnegative
              · simpa only [probabilityRowActionIterate_val] using ih
        _ = C.coefficient ^ (n + 1) * rowDistance μ.val ν.val := by
              rw [pow_succ]
              ring

/-- Public CC-T2 release theorem.  Existence is represented honestly by the
supplied stationary witness `π`; the theorem proves its uniqueness, the exact
pair/fixed/diameter quotients, and every geometric horizon. -/
theorem CC_T2_residual_fixed_point_geometry
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν π : ProbabilityRow α) (η : Rat)
    (hπ : ExactFixed E π)
    (hμ : ApproxFixed E μ η) (hν : ApproxFixed E ν η) :
    (rowDistance μ.val ν.val ≤
      (residual μ E + residual ν E) / (1 - C.coefficient)) ∧
    (rowDistance μ.val π.val ≤ residual μ E / (1 - C.coefficient)) ∧
    (rowDistance μ.val ν.val ≤ (2 * η) / (1 - C.coefficient)) ∧
    (∀ σ : ProbabilityRow α, ExactFixed E σ → σ = π) ∧
    (∀ n : Nat, rowDistance (rowActionIterate E n μ)
      (rowActionIterate E n ν) ≤
        C.coefficient ^ n * rowDistance μ.val ν.val) := by
  exact ⟨distance_le_residuals_div_gap E C μ ν,
    distance_to_fixed_le_residual_div_gap E C μ π hπ,
    approxFixed_diameter_div_gap E C μ ν η hμ hν,
    fun σ hσ => exactFixed_unique_of_contractive E C σ π hσ hπ,
    fun n => rowActionIterate_contraction E C n μ ν⟩

/-- The one-state finite carrier has an exact stationary probability row. -/
theorem stationary_exists_of_unique [Unique α]
    (E : StochasticKernel α α) : ∃ π : ProbabilityRow α, ExactFixed E π := by
  let π : ProbabilityRow α :=
    { val := fun _ => 1
      nonnegative := by intro _; norm_num
      mass_one := by simp [rowMass] }
  refine ⟨π, ?_⟩
  unfold ExactFixed
  funext x
  have hx : x = default := Unique.eq_default x
  subst x
  have hE : E.val default default = 1 := by
    simpa [rowMass] using E.row_mass_one default
  simpa [rowMul, π] using hE

/-- CC-T2 with its stationary witness constructed on a singleton carrier. -/
theorem CC_T2_singleton_existence_and_bound [Unique α]
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ : ProbabilityRow α) :
    ∃ π : ProbabilityRow α, ExactFixed E π ∧
      rowDistance μ.val π.val ≤ residual μ E / (1 - C.coefficient) ∧
      (∀ σ : ProbabilityRow α, ExactFixed E σ → σ = π) := by
  obtain ⟨π, hπ⟩ := stationary_exists_of_unique E
  exact ⟨π, hπ, distance_to_fixed_le_residual_div_gap E C μ π hπ,
    fun σ hσ => exactFixed_unique_of_contractive E C σ π hσ hπ⟩

/-- A finite stochastic rational matrix has a nonzero rational fixed row. -/
theorem nonzero_signed_fixed_exists [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α) :
    ∃ v : Row α, v ≠ 0 ∧ rowMul v E.val = v := by
  let A : Matrix α α Rat := 1 - Matrix.transpose E.val
  let one : α → Rat := fun _ => 1
  have hone : one ≠ 0 := by
    intro h
    have hx := congrFun h (Classical.choice inferInstance)
    norm_num [one] at hx
  have hleft : Matrix.vecMul one A = 0 := by
    funext j
    simp only [A, one, Matrix.vecMul, dotProduct, Pi.zero_apply,
      Matrix.sub_apply, Matrix.transpose_apply,
      one_mul, Finset.sum_sub_distrib]
    rw [show (∑ x, E.val j x) = 1 from E.row_mass_one j]
    simp [Matrix.one_apply]
  have hdet : A.det = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.mp ⟨one, hone, hleft⟩
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hvne, ?_⟩
  funext j
  have hj := congrFun hv j
  simp only [A, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sub_apply,
    Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib] at hj
  simp only [rowMul]
  simp [Matrix.one_apply] at hj
  calc
    ∑ a, v a * E.val a j = ∑ a, E.val a j * v a := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = v j := (sub_eq_zero.mp hj).symm

/-- Probability-row contraction extends to every zero-total signed row. -/
theorem zeroTotalContraction_of_probabilityContraction
    (E : StochasticKernel α α) (c : Rat)
    (hcontract : ProbabilityContractionBound E c)
    (e : Row α) (he : ZeroTotal e) :
    tv (rowMul e E.val) ≤ tv e * c := by
  classical
  let p : Row α := fun x => max (e x) 0
  let q : Row α := fun x => max (-e x) 0
  have hp : ∀ x, 0 ≤ p x := fun x => le_max_right _ _
  have hq : ∀ x, 0 ≤ q x := fun x => le_max_right _ _
  have hpq : ∀ x, p x - q x = e x := by
    intro x
    exact max_zero_sub_max_neg_zero_eq_self (e x)
  have hmass : rowMass p = rowMass q := by
    have hzero : Finset.univ.sum (fun x : α => p x - q x) = 0 := by
      calc
        Finset.univ.sum (fun x : α => p x - q x) = Finset.univ.sum e := by
          apply Finset.sum_congr rfl
          intro x _
          exact hpq x
        _ = 0 := he
    unfold rowMass
    rw [Finset.sum_sub_distrib] at hzero
    exact sub_eq_zero.mp hzero
  let t : Rat := rowMass p
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun x _ => hp x)
  by_cases ht : t = 0
  · have hpzero : p = 0 := by
      funext x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => hp y)).mp ht x (Finset.mem_univ x)
      simpa [p] using hx
    have hqzero : q = 0 := by
      have hqt : rowMass q = 0 := hmass.symm.trans ht
      funext x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => hq y)).mp hqt x (Finset.mem_univ x)
      simpa [q] using hx
    have hezero : e = 0 := by
      funext x
      have hx := hpq x
      rw [congrFun hpzero x, congrFun hqzero x] at hx
      simpa using hx.symm
    subst e
    simp [rowMul, tv, l1]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    let μ : ProbabilityRow α :=
      { val := fun x => p x / t
        nonnegative := by intro x; exact div_nonneg (hp x) ht0
        mass_one := by
          change (∑ x, p x / t) = 1
          rw [← Finset.sum_div]
          exact div_self ht }
    let ν : ProbabilityRow α :=
      { val := fun x => q x / t
        nonnegative := by intro x; exact div_nonneg (hq x) ht0
        mass_one := by
          change (∑ x, q x / t) = 1
          rw [← Finset.sum_div]
          change rowMass q / t = 1
          rw [← hmass]
          exact div_self ht }
    have hrep : e = scaleRow t (subRow μ.val ν.val) := by
      funext x
      have hx := hpq x
      dsimp [scaleRow, subRow, μ, ν]
      field_simp
      linear_combination -hx
    have htv : tv e = t * rowDistance μ.val ν.val := by
      rw [hrep, tv_scale_of_nonneg t ht0]
      rfl
    calc
      tv (rowMul e E.val) = t * rowDistance
          (rowMul μ.val E.val) (rowMul ν.val E.val) := by
        rw [hrep, rowMul_scale, rowMul_subRow,
          tv_scale_of_nonneg t ht0]
        rfl
      _ ≤ t * (c * rowDistance μ.val ν.val) :=
        mul_le_mul_of_nonneg_left (hcontract μ ν) ht0
      _ = tv e * c := by rw [htv]; ring

/-- A nonzero fixed signed row of a strict contraction has nonzero total mass. -/
theorem nonzero_mass_of_nonzero_signed_fixed
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (v : Row α) (hv : v ≠ 0) (hfix : rowMul v E.val = v) :
    rowMass v ≠ 0 := by
  intro hm
  have hc := zeroTotalContraction_of_probabilityContraction
    E C.coefficient C.contracts v hm
  rw [hfix] at hc
  have htvne : tv v ≠ 0 := by
    intro hzero
    apply hv
    apply (rowDistance_eq_zero_iff v 0).mp
    have hs : subRow v (0 : Row α) = v := by
      funext x
      simp [subRow]
    simpa [rowDistance, hs] using hzero
  have htvpos : 0 < tv v := lt_of_le_of_ne (tv_nonnegative v) (Ne.symm htvne)
  nlinarith [C.strict]

/-- Rational normalization of a signed fixed vector produces a fixed row of
mass one; positivity is proved separately. -/
theorem normalized_signed_fixed
    (E : StochasticKernel α α) (v : Row α)
    (hfix : rowMul v E.val = v) (hm : rowMass v ≠ 0) :
    ∃ r : Row α, rowMass r = 1 ∧ rowMul r E.val = r := by
  let r : Row α := fun x => v x / rowMass v
  refine ⟨r, ?_, ?_⟩
  · change (∑ x, v x / rowMass v) = 1
    rw [← Finset.sum_div]
    exact div_self hm
  · funext x
    have hx := congrFun hfix x
    change (∑ y, (v y / rowMass v) * E.val y x) = v x / rowMass v
    calc
      (∑ y, (v y / rowMass v) * E.val y x) =
          (∑ y, v y * E.val y x) / rowMass v := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = v x / rowMass v := by rw [← rowMul_apply, hx]

/-- Iterates of a probability row approach any mass-one signed fixed row
geometrically in total variation. -/
theorem iterate_distance_to_signed_fixed
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (r : Row α) (hrmass : rowMass r = 1)
    (hrfix : rowMul r E.val = r) (μ : ProbabilityRow α) :
    ∀ n : Nat,
      tv (subRow (rowActionIterate E n μ) r) ≤
        C.coefficient ^ n * tv (subRow μ.val r) := by
  have hzero (n : Nat) :
      ZeroTotal (subRow (rowActionIterate E n μ) r) := by
    unfold ZeroTotal rowMass subRow
    rw [Finset.sum_sub_distrib]
    change rowMass (rowActionIterate E n μ) - rowMass r = 0
    rw [← probabilityRowActionIterate_val,
      (probabilityRowActionIterate E n μ).mass_one, hrmass]
    ring
  have hstep (n : Nat) :
      subRow (rowActionIterate E (n + 1) μ) r =
        rowMul (subRow (rowActionIterate E n μ) r) E.val := by
    rw [rowMul_subRow, hrfix]
    rfl
  intro n
  induction n with
  | zero => simp [rowActionIterate]
  | succ n ih =>
      rw [hstep]
      calc
        tv (rowMul (subRow (rowActionIterate E n μ) r) E.val)
            ≤ tv (subRow (rowActionIterate E n μ) r) * C.coefficient :=
          zeroTotalContraction_of_probabilityContraction
            E C.coefficient C.contracts _ (hzero n)
        _ ≤ (C.coefficient ^ n * tv (subRow μ.val r)) * C.coefficient :=
          mul_le_mul_of_nonneg_right ih C.nonnegative
        _ = C.coefficient ^ (n + 1) * tv (subRow μ.val r) := by
          rw [pow_succ]
          ring

/-- The geometric bound forces every coordinate of a mass-one rational fixed
row to be nonnegative. The starting row may be any probability row. -/
theorem signed_fixed_nonnegative_of_contractive
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (r : Row α) (hrmass : rowMass r = 1)
    (hrfix : rowMul r E.val = r) (μ : ProbabilityRow α) :
    NonnegativeRow r := by
  classical
  have hcoordinate (d : Row α) (j : α) : |d j| ≤ 2 * tv d := by
    have hs : |d j| ≤ ∑ x, |d x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg (d x)) (Finset.mem_univ j)
    unfold tv l1
    nlinarith
  intro j
  by_contra hnot
  have hrneg : r j < 0 := lt_of_not_ge hnot
  let D : Rat := tv (subRow μ.val r)
  have hD : 0 ≤ D := tv_nonnegative _
  have hden : 0 < 2 * (D + 1) := by linarith
  have heps : 0 < (-r j) / (2 * (D + 1)) :=
    div_pos (neg_pos.mpr hrneg) hden
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one heps C.strict
  have hsmall : 2 * (D + 1) * C.coefficient ^ n < -r j :=
    by simpa [mul_comm] using (lt_div_iff₀ hden).mp hn
  let d : Row α := subRow (rowActionIterate E n μ) r
  have htv : tv d ≤ C.coefficient ^ n * D :=
    iterate_distance_to_signed_fixed E C r hrmass hrfix μ n
  have hcoord : d j ≤ 2 * tv d := (abs_le.mp (hcoordinate d j)).2
  have hμnon : 0 ≤ (rowActionIterate E n μ) j := by
    simpa only [probabilityRowActionIterate_val] using
      (probabilityRowActionIterate E n μ).nonnegative j
  have hdj : d j = (rowActionIterate E n μ) j - r j := rfl
  nlinarith [pow_nonneg C.nonnegative n]

/-- Every strict finite rational contraction has a stationary probability row. -/
theorem stationary_exists_of_contractive [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α) (C : ContractiveCompletion E) :
    ∃ π : ProbabilityRow α, ExactFixed E π := by
  obtain ⟨v, hvne, hvfix⟩ := nonzero_signed_fixed_exists E
  have hmass := nonzero_mass_of_nonzero_signed_fixed E C v hvne hvfix
  obtain ⟨r, hrmass, hrfix⟩ := normalized_signed_fixed E v hvfix hmass
  let x : α := Classical.choice inferInstance
  let μ : ProbabilityRow α :=
    ⟨E.val x, E.nonnegative x, E.row_mass_one x⟩
  let π : ProbabilityRow α :=
    ⟨r, signed_fixed_nonnegative_of_contractive E C r hrmass hrfix μ,
      hrmass⟩
  exact ⟨π, hrfix⟩

/-- CC-T2 with its stationary witness constructed on every nonempty finite
rational carrier, followed by the existing uniqueness and conditioning laws. -/
theorem CC_T2_existence_and_bound [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (μ ν : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed E μ η) (hν : ApproxFixed E ν η) :
    ∃ π : ProbabilityRow α,
      ExactFixed E π ∧
      (rowDistance μ.val ν.val ≤
        (residual μ E + residual ν E) / (1 - C.coefficient)) ∧
      (rowDistance μ.val π.val ≤ residual μ E / (1 - C.coefficient)) ∧
      (rowDistance μ.val ν.val ≤ (2 * η) / (1 - C.coefficient)) ∧
      (∀ σ : ProbabilityRow α, ExactFixed E σ → σ = π) ∧
      (∀ n : Nat, rowDistance (rowActionIterate E n μ)
        (rowActionIterate E n ν) ≤
          C.coefficient ^ n * rowDistance μ.val ν.val) := by
  obtain ⟨π, hπ⟩ := stationary_exists_of_contractive E C
  exact ⟨π, hπ,
    CC_T2_residual_fixed_point_geometry E C μ ν π η hπ hμ hν⟩

/-- The all-pairs row diameter controls every zero-sum signed row. The finite
transport theorem applies through the constant one-fiber reached lens. -/
theorem dobrushin_zeroTotalContraction [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α) (c : Rat)
    (hdiam : ContractionCoefficientBound E c) :
    ZeroTotalContractionBound E c := by
  let f : ReachedLens α Unit :=
    { map := fun _ => ()
      reached := by
        intro u
        exact ⟨Classical.choice inferInstance, by cases u; rfl⟩ }
  have hc : 0 ≤ c := by
    let x : α := Classical.choice inferInstance
    have hx := hdiam x x
    simpa [rowDistance_self] using hx
  have hfiber : FiberDiameterBound f E.val c := by
    intro x y _
    exact hdiam x y
  have hop : BlockBalancedOperatorBound f E.val c :=
    fiberDiameter_implies_blockBalancedOperator_proved f E.val c hc hfiber
  intro w hw
  apply hop w
  unfold BlockBalanced
  funext u
  cases u
  simpa [rowMul, ReachedLens.qKernel, f, ZeroTotal, rowMass, zeroRow] using hw

/-- The exact finite Dobrushin coefficient: the maximum TV distance between
two stochastic rows. -/
noncomputable def dobrushinCoefficient [Nonempty α]
    (E : StochasticKernel α α) : Rat :=
  (Finset.univ : Finset (α × α)).sup' Finset.univ_nonempty
    (fun p => rowDistance (E.val p.1) (E.val p.2))

/-- The finite maximum is attained and bounds every pair of rows. -/
noncomputable def exactDobrushinCoefficient [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α) :
    ExactContractionCoefficient E (dobrushinCoefficient E) := by
  classical
  let s : Finset (α × α) := Finset.univ
  let value : α × α → Rat :=
    fun p => rowDistance (E.val p.1) (E.val p.2)
  let p := Classical.choose
    (Finset.exists_max_image s value Finset.univ_nonempty)
  have hmax := (Classical.choose_spec
    (Finset.exists_max_image s value Finset.univ_nonempty)).2
  refine { upper := ?_, left := p.1, right := p.2, attains := ?_ }
  · intro x y
    exact Finset.le_sup' value (Finset.mem_univ (x, y))
  · apply le_antisymm
    · exact Finset.le_sup' value (Finset.mem_univ p)
    · apply Finset.sup'_le
      intro q _
      exact hmax q (Finset.mem_univ q)

/-- Exact row-diameter strictness supplies the complete probability-row
contraction certificate, without a caller-supplied `contracts` field. -/
noncomputable def contractiveCompletionOfDobrushin
    [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α)
    (hstrict : dobrushinCoefficient E < 1) : ContractiveCompletion E where
  coefficient := dobrushinCoefficient E
  nonnegative := exactContractionCoefficient_nonnegative E _
    (exactDobrushinCoefficient E)
  strict := hstrict
  boundsRows := (exactDobrushinCoefficient E).upper
  contracts := probabilityContraction_of_zeroTotal E _
    (dobrushin_zeroTotalContraction E _
      (exactDobrushinCoefficient E).upper)

/-- The strict exact Dobrushin coefficient alone constructs a stationary row. -/
theorem stationary_exists_of_dobrushin [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α)
    (hstrict : dobrushinCoefficient E < 1) :
    ∃ π : ProbabilityRow α, ExactFixed E π :=
  stationary_exists_of_contractive E
    (contractiveCompletionOfDobrushin E hstrict)

/-- CC-T2 under the paper's sole numerical hypothesis: the exact finite
Dobrushin row diameter is below one. -/
theorem CC_T2_existence_and_bound_of_dobrushin
    [DecidableEq α] [Nonempty α]
    (E : StochasticKernel α α)
    (hstrict : dobrushinCoefficient E < 1)
    (μ ν : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed E μ η) (hν : ApproxFixed E ν η) :
    ∃ π : ProbabilityRow α,
      ExactFixed E π ∧
      (rowDistance μ.val ν.val ≤
        (residual μ E + residual ν E) / (1 - dobrushinCoefficient E)) ∧
      (rowDistance μ.val π.val ≤
        residual μ E / (1 - dobrushinCoefficient E)) ∧
      (rowDistance μ.val ν.val ≤
        (2 * η) / (1 - dobrushinCoefficient E)) ∧
      (∀ σ : ProbabilityRow α, ExactFixed E σ → σ = π) ∧
      (∀ n : Nat, rowDistance (rowActionIterate E n μ)
        (rowActionIterate E n ν) ≤
          dobrushinCoefficient E ^ n * rowDistance μ.val ν.val) := by
  let C := contractiveCompletionOfDobrushin E hstrict
  simpa [C, contractiveCompletionOfDobrushin] using
    CC_T2_existence_and_bound E C μ ν η hμ hν

end ConditioningClosure
