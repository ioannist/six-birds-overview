import SixBirdsNeedles.MainCore.CriticalPair
import SixBirdsNeedles.XiCore.QuantitativeRepair
import Mathlib.Analysis.InnerProductSpace.Trace
/-! Selection of an actual admissible dictionary probe by maximal target capture.
Geometric coverage yields trace contraction; it need not give operator contraction.
The selector uses classical exact real comparison, with no computational complexity claim. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.MainCore
open XiCore
variable {E F G H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance ProbeSelection_complete_E : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance ProbeSelection_complete_F : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance ProbeSelection_complete_G : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance ProbeSelection_complete_H : CompleteSpace H := FiniteDimensional.complete ℝ H

/-- Ordinary finite-dimensional trace of the positive target residual. -/
def residualTrace (D : E →L[ℝ] G) (L : E →L[ℝ] F) : ℝ :=
  LinearMap.trace ℝ G (xi D L).toLinearMap

/-- Actual trace removed by this probe, derived below from the Xi extension law. -/
def captureScore (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : E →L[ℝ] H) : ℝ :=
  LinearMap.trace ℝ G (gram (capturedTarget D L M)).toLinearMap

theorem score_eq_loss (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : E →L[ℝ] H) :
    captureScore D L M = residualTrace D L - residualTrace D (joint L M) := by
  rw [captureScore, ← extension_exact_loss]
  simp [residualTrace]

theorem score_eq_sum {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ G)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : E →L[ℝ] H) :
    captureScore D L M = ∑ k, ‖(residualMap M L).kerᗮ.starProjection (((residualMap D L)†) (b k))‖ ^ 2 := by
  rw [captureScore, ← extension_exact_loss, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro k _
  exact extension_direction_loss D L M (b k)

theorem residualTrace_eq_sum {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ G)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) :
    residualTrace D L = ∑ k, ‖((residualMap D L)†) (b k)‖ ^ 2 := by
  rw [residualTrace, projection_identity, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro k _
  exact gram_quadratic (residualMap D L) (b k)

theorem coverage_total (D : E →L[ℝ] G) (L : E →L[ℝ] F)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (γ : ℝ)
    (hcover : ∀ x ∈ (residualMap D L)†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖(residualMap (M i) L).kerᗮ.starProjection x‖ ^ 2) :
    γ * residualTrace D L ≤ ∑ i ∈ s, captureScore D L (M i) := by
  let b := stdOrthonormalBasis ℝ G
  rw [residualTrace_eq_sum b, Finset.mul_sum]
  simp_rw [score_eq_sum b]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => hcover _ ⟨b k, rfl⟩

omit [FiniteDimensional ℝ H] in
/-- Collective lower frame and upper probe bounds supply the geometric coverage
condition, even when every individual probe has a kernel on the target support. -/
theorem coverage_of_probe_frame_bounds (T : E →L[ℝ] G) (V : ι → E →L[ℝ] H)
    (s : Finset ι) {c K : ℝ} (hK : 0 < K) (hupper : ∀ i ∈ s, ‖V i‖ ≤ K)
    (hlower : ∀ x ∈ T†.range, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖V i x‖ ^ 2) :
    ∀ x ∈ T†.range, (c / K) ^ 2 * ‖x‖ ^ 2 ≤
      ∑ i ∈ s, ‖(V i).kerᗮ.starProjection x‖ ^ 2 := by
  intro x hx
  have hb (i : ι) (hi : i ∈ s) :
      ‖V i x‖ ^ 2 ≤ K ^ 2 * ‖(V i).kerᗮ.starProjection x‖ ^ 2 := by
    have hn : ‖V i x‖ ≤ K * ‖(V i).kerᗮ.starProjection x‖ := calc
      ‖V i x‖ = ‖V i ((V i).kerᗮ.starProjection x)‖ :=
        congrArg norm (apply_project_ker_orthogonal (V i) x).symm
      _ ≤ ‖V i‖ * ‖(V i).kerᗮ.starProjection x‖ := (V i).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hupper i hi) (norm_nonneg _)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  apply le_of_mul_le_mul_left (a := K ^ 2) _ (sq_pos_of_pos hK)
  calc
    K ^ 2 * ((c / K) ^ 2 * ‖x‖ ^ 2) = c ^ 2 * ‖x‖ ^ 2 := by
      field_simp
    _ ≤ ∑ i ∈ s, ‖V i x‖ ^ 2 := hlower x hx
    _ ≤ ∑ i ∈ s, K ^ 2 * ‖(V i).kerᗮ.starProjection x‖ ^ 2 := Finset.sum_le_sum hb
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A maximizing admissible dictionary index; ties need not be unique. -/
def greedyIndex (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) : ι :=
  Classical.choose (s.exists_max_image (fun i => captureScore D L (M i)) hs)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem greedy_mem_max (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) :
    greedyIndex D L M s hs ∈ s ∧ ∀ i ∈ s,
      captureScore D L (M i) ≤ captureScore D L (M (greedyIndex D L M s hs)) :=
  Classical.choose_spec (s.exists_max_image (fun i => captureScore D L (M i)) hs)

theorem greedy_capture (D : E →L[ℝ] G) (L : E →L[ℝ] F)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty) (γ : ℝ)
    (hcover : ∀ x ∈ (residualMap D L)†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖(residualMap (M i) L).kerᗮ.starProjection x‖ ^ 2) :
    (γ / s.card) * residualTrace D L ≤ captureScore D L (M (greedyIndex D L M s hs)) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum := Finset.sum_le_sum (fun i hi => (greedy_mem_max D L M s hs).2 i hi)
  have h := (coverage_total D L M s γ hcover).trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  simpa only [mul_comm] using h

theorem greedy_contraction (D : E →L[ℝ] G) (L : E →L[ℝ] F)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty) (γ : ℝ)
    (hcover : ∀ x ∈ (residualMap D L)†.range,
      γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖(residualMap (M i) L).kerᗮ.starProjection x‖ ^ 2) :
    residualTrace D (joint L (M (greedyIndex D L M s hs))) ≤
      (1 - γ / s.card) * residualTrace D L := by
  have h := greedy_capture D L M s hs γ hcover
  rw [score_eq_loss] at h
  linarith
end SixBirdsNeedles.MainCore
