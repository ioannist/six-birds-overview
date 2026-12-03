import SixBirdsNeedles.MainCore.AuditSelection
import SixBirdsNeedles.XiCore.Ladders

/-! An actual greedy repair sequence on a fixed finite normalized carrier.
Each new native map reencodes a joint extension with exactly the same kernel.
Coverage is checked on the residual support of the constructed stages. -/
noncomputable section
open Filter
open scoped InnerProduct InnerProductSpace Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {E F G H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance GreedyRepair_complete_E : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance GreedyRepair_complete_F : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance GreedyRepair_complete_G : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance GreedyRepair_complete_H : CompleteSpace H := FiniteDimensional.complete ℝ H

/-- Reencode native information on E by its orthogonal support projection. -/
def nativeExtension (L : E →L[ℝ] F) (M : E →L[ℝ] H) : E →L[ℝ] E :=
  (joint L M).kerᗮ.starProjection

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem nativeExtension_kernel (L : E →L[ℝ] F) (M : E →L[ℝ] H) :
    (nativeExtension L M).ker = (joint L M).ker := by
  simp [nativeExtension, Submodule.ker_starProjection]

theorem nativeExtension_xi (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : E →L[ℝ] H) :
    xi D (nativeExtension L M) = xi D (joint L M) :=
  xi_eq_of_ker_eq D _ _ (nativeExtension_kernel L M)

/-- The selected probe comes from the declared finite dictionary. -/
def greedyNativeStep (D : E →L[ℝ] G) (L : E →L[ℝ] E)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty) : E →L[ℝ] E :=
  nativeExtension L (M (greedyIndex D L M s hs))

def greedyNativeSequence (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => L₀
  | n + 1 => greedyNativeStep D (greedyNativeSequence D M s hs L₀ n) M s hs

theorem residualTrace_nonnegative (D : E →L[ℝ] G) (L : E →L[ℝ] F) :
    0 ≤ residualTrace D L := by
  rw [residualTrace_eq_sum (stdOrthonormalBasis ℝ G)]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem greedy_sequence_step (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) (γ : ℝ) (n : ℕ)
    (hcover : ∀ x ∈ (residualMap D (greedyNativeSequence D M s hs L₀ n))†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s,
        ‖(residualMap (M i) (greedyNativeSequence D M s hs L₀ n)).kerᗮ.starProjection x‖ ^ 2) :
    residualTrace D (greedyNativeSequence D M s hs L₀ (n + 1)) ≤
      (1 - γ / s.card) * residualTrace D (greedyNativeSequence D M s hs L₀ n) := by
  have h := greedy_contraction D (greedyNativeSequence D M s hs L₀ n) M s hs γ hcover
  simpa only [greedyNativeSequence, greedyNativeStep, residualTrace, nativeExtension_xi] using h

/-- Uniform geometric coverage on the constructed states supplies a quantitative rate. -/
theorem greedy_sequence_bound (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {γ : ℝ} (hγ : γ ≤ s.card)
    (hcover : ∀ n, ∀ x ∈ (residualMap D (greedyNativeSequence D M s hs L₀ n))†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s,
        ‖(residualMap (M i) (greedyNativeSequence D M s hs L₀ n)).kerᗮ.starProjection x‖ ^ 2)
    (n : ℕ) :
    residualTrace D (greedyNativeSequence D M s hs L₀ n) ≤
      (1 - γ / s.card) ^ n * residualTrace D L₀ := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have ha : 0 ≤ 1 - γ / s.card := sub_nonneg.mpr ((div_le_one hc).mpr hγ)
  have h := Ladders.propagation_bound
    (fun k => residualTrace D (greedyNativeSequence D M s hs L₀ k))
    (fun _ => 1 - γ / s.card) (fun _ => 0) (fun _ => ha)
    (fun k => by simpa using greedy_sequence_step D M s hs L₀ γ k (hcover k)) n
  simpa [Ladders.weight, Ladders.accumulated, greedyNativeSequence] using h

/-- A genuine trace limit for the constructed sequence, not merely a proposed recurrence. -/
theorem greedy_sequence_trace_tendsto_zero (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : γ ≤ s.card)
    (hcover : ∀ n, ∀ x ∈ (residualMap D (greedyNativeSequence D M s hs L₀ n))†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s,
        ‖(residualMap (M i) (greedyNativeSequence D M s hs L₀ n)).kerᗮ.starProjection x‖ ^ 2) :
    Tendsto (fun n => residualTrace D (greedyNativeSequence D M s hs L₀ n)) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have ha : 0 ≤ 1 - γ / s.card := sub_nonneg.mpr ((div_le_one hc).mpr hγ)
  have ha1 : 1 - γ / s.card < 1 := by linarith [div_pos hγ0 hc]
  apply squeeze_zero (fun n => residualTrace_nonnegative _ _)
    (greedy_sequence_bound D M s hs L₀ hγ hcover)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const (residualTrace D L₀)

end SixBirdsNeedles.MainCore
