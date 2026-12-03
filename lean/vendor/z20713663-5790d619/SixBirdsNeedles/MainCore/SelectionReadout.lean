import SixBirdsNeedles.MainCore.GreedyRepair
import SixBirdsNeedles.XiCore.FiniteReadout

/-! Strong return of a vanishing positive trace on a fixed finite response.
This does not assert a dimension-uniform or smoothed-to-strong return. -/
noncomputable section
open Filter
open scoped InnerProduct InnerProductSpace Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
local instance SelectionReadout_complete_G : CompleteSpace G := FiniteDimensional.complete ℝ G

/-- Trace collapse gives operator-norm collapse here because the response space
is fixed and finite and the operators are positive. -/
theorem finite_positive_trace_tendsto_zero (X : ℕ → G →L[ℝ] G)
    (hX : ∀ n, (X n).IsPositive)
    (htrace : Tendsto (fun n => LinearMap.trace ℝ G (X n).toLinearMap) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ G
  have hread (i) : Tendsto (fun n => auditCost (X n) (b i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hX n).re_inner_nonneg_right (b i)) _ htrace
    intro n
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.single_le_sum (fun j _ => (hX n).re_inner_nonneg_right (b j)) (Finset.mem_univ i)
  have hsum : Tendsto (fun n => ∑ i, Real.sqrt (auditCost (X n) (b i))) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ (fun i _ =>
      Real.continuous_sqrt.continuousAt.tendsto.comp (hread i))
    simpa using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => positive_norm_bound b (X n) (hX n))
  simpa using hsum.pow 2

variable {E H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance SelectionReadout_complete_E : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance SelectionReadout_complete_H : CompleteSpace H := FiniteDimensional.complete ℝ H

/-- Actual greedy dictionary repair eliminates the operator residual under
uniform coverage on its constructed stages, on this fixed finite carrier. -/
theorem greedy_sequence_residual_tendsto_zero (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : γ ≤ s.card)
    (hcover : ∀ n, ∀ x ∈ (residualMap D (greedyNativeSequence D M s hs L₀ n))†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s,
        ‖(residualMap (M i) (greedyNativeSequence D M s hs L₀ n)).kerᗮ.starProjection x‖ ^ 2) :
    Tendsto (fun n => xi D (greedyNativeSequence D M s hs L₀ n)) atTop (𝓝 0) := by
  apply finite_positive_trace_tendsto_zero _ (fun n => xi_positive _ _)
  exact greedy_sequence_trace_tendsto_zero D M s hs L₀ hγ0 hγ hcover

end SixBirdsNeedles.MainCore
