import SixBirdsNeedles.XiCore.Energy
import Mathlib.Analysis.SpecificLimits.Basic

/-! A proved weak-to-strong return in a *fixed finite-dimensional* response space.
Its dimension-dependent bound is not uniform over growing carriers and is not
an H^{-s}-to-L-infinity theorem.
-/
noncomputable section
open Filter
open scoped InnerProduct InnerProductSpace Topology
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance FiniteReadout_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance FiniteReadout_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem norm_le_basis_sum (b : OrthonormalBasis ι 𝕜 E) (T : E →L[𝕜] F) :
    ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
  apply T.opNorm_le_bound (Finset.sum_nonneg (fun i _ => norm_nonneg _))
  intro x
  have hx : T x = ∑ i, inner 𝕜 (b i) x • T (b i) := by
    have h := congrArg T (b.sum_repr x)
    simpa only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] using h.symm
  rw [hx, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_inner_le_norm (𝕜 := 𝕜) (b i) x
  simpa only [b.norm_eq_one, one_mul] using h

/-- A finite, explicit norm-return bound from positive quadratic readouts. -/
theorem positive_norm_bound (b : OrthonormalBasis ι 𝕜 E)
    (C : E →L[𝕜] E) (hC : C.IsPositive) :
    ‖C‖ ≤ (∑ i, Real.sqrt (auditCost C (b i))) ^ 2 := by
  let Q := energyFactor C hC
  have hn : ‖C‖ = ‖Q.synthesis†‖ ^ 2 := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self (Q.synthesis†)
    simp only [ContinuousLinearMap.adjoint_adjoint] at h
    change ‖gram Q.synthesis‖ = _ at h
    simpa only [Q.gram_eq, pow_two] using h
  have h := norm_le_basis_sum b (Q.synthesis†)
  have hb (i : ι) : ‖(Q.synthesis†) (b i)‖ = Real.sqrt (auditCost C (b i)) := by
    rw [Q.cost_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  simp only [hb] at h
  rw [hn]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- On a fixed finite-dimensional space, vanishing positive quadratic readouts
really does imply operator-norm convergence. The return estimate is above. -/
theorem positive_quadratic_tendsto_zero (X : ℕ → E →L[𝕜] E)
    (hX : ∀ n, (X n).IsPositive)
    (hquad : ∀ z, Tendsto (fun n => auditCost (X n) z) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) := by
  let b := stdOrthonormalBasis 𝕜 E
  have hsum : Tendsto (fun n => ∑ i, Real.sqrt (auditCost (X n) (b i))) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ (fun i _ => Real.continuous_sqrt.continuousAt.tendsto.comp (hquad (b i)))
    simpa using h
  have hnorm : Tendsto (fun n => ‖X n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => positive_norm_bound b (X n) (hX n))
    simpa using hsum.pow 2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end SixBirdsNeedles.XiCore
