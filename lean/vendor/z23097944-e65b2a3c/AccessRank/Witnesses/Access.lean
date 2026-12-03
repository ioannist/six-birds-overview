import AccessRank.Core
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

namespace AccessRank.Witnesses

/-- W-D2-1: the first coordinate probe on rational two-space. -/
def xProbe : Module.Dual ℚ (Fin 2 → ℚ) where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- W-D2-1: the second coordinate probe on rational two-space. -/
def yProbe : Module.Dual ℚ (Fin 2 → ℚ) where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- W-D2-1: the sum probe `x+y`. -/
def sumProbe : Module.Dual ℚ (Fin 2 → ℚ) := xProbe + yProbe

/-- W-D2-1: the single-sum-probe presentation. -/
def sumPresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 1
  probes _ := sumProbe

/-- W-D2-1: the two-coordinate-probe presentation. -/
def coordinatePresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 2
  probes i := if i = 0 then xProbe else yProbe

/-- W-D2-1: the repeated first-coordinate-probe presentation. -/
def repeatedPresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 3
  probes _ := xProbe

/-- W-D2-1 claim 1: all three presentations use the same two-dimensional
state carrier. -/
theorem WD2_1_common_dimension : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by
  simp

/-- W-D2-1 claim 3: the three admitted families have respectively one,
two, and three probe occurrences. -/
theorem WD2_1_probe_counts :
    Fintype.card sumPresentation.Probe = 1 ∧
      Fintype.card coordinatePresentation.Probe = 2 ∧
      Fintype.card repeatedPresentation.Probe = 3 := by
  decide

/-- W-D2-1 claim 4: the second coordinate is absent from the single sum
probe, and present in the two-coordinate family. -/
theorem WD2_1_target_identifiability :
    yProbe ∉ sumPresentation.accessSpace ∧
      yProbe ∈ coordinatePresentation.accessSpace := by
  constructor
  · intro h
    have hs : yProbe ∈ Submodule.span ℚ ({sumProbe} : Set (Module.Dual ℚ (Fin 2 → ℚ))) := by
      simpa [LinearAccess.accessSpace, sumPresentation] using h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
    have h0 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![1, 0])) hc
    have h1 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![0, 1])) hc
    norm_num [sumProbe, xProbe, yProbe] at h0 h1
    linarith
  · apply Submodule.subset_span
    show yProbe ∈ Set.range coordinatePresentation.probes
    exact ⟨(show coordinatePresentation.Probe from (1 : Fin 2)),
      by simp [coordinatePresentation]⟩

/-- T6: adding the missing `y` readout to the single sum probe is a
declared refinement of the admitted family. -/
def refinedPresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 2
  probes i := if i = 0 then sumProbe else yProbe

/-- T6: the refined package identifies the previously missing target. -/
theorem T6_missing_readout_repaired :
    yProbe ∈ refinedPresentation.accessSpace := by
  apply Submodule.subset_span
  show yProbe ∈ Set.range refinedPresentation.probes
  exact ⟨(show refinedPresentation.Probe from (1 : Fin 2)),
    by simp [refinedPresentation]⟩

/-- W-D2-8: a one-probe package admitting only the first coordinate. -/
def xOnlyPresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 1
  probes _ := xProbe

/-- W-D2-8: a one-probe package admitting only the second coordinate. -/
def yOnlyPresentation : LinearAccess (Fin 2 → ℚ) where
  Probe := Fin 1
  probes _ := yProbe

/-- W-D2-8: the two coordinate probes are nonzero as linear functionals. -/
theorem xProbe_ne_zero : xProbe ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![1, 0])) h
  norm_num [xProbe] at hh

theorem yProbe_ne_zero : yProbe ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![0, 1])) h
  norm_num [yProbe] at hh

/-- W-D2-8: both one-coordinate presentations have access rank one. -/
theorem WD2_8_equal_rank :
    xOnlyPresentation.accessRank = 1 ∧ yOnlyPresentation.accessRank = 1 := by
  constructor
  · change Module.finrank ℚ xOnlyPresentation.accessSpace = 1
    have h : xOnlyPresentation.accessSpace = ℚ ∙ xProbe := by
      simp [LinearAccess.accessSpace, xOnlyPresentation]
    rw [h, finrank_span_singleton xProbe_ne_zero]
  · change Module.finrank ℚ yOnlyPresentation.accessSpace = 1
    have h : yOnlyPresentation.accessSpace = ℚ ∙ yProbe := by
      simp [LinearAccess.accessSpace, yOnlyPresentation]
    rw [h, finrank_span_singleton yProbe_ne_zero]

/-- W-D2-8: the first package records its independently supplied source. -/
def firstReceipt : SourcePriceReceipt := ⟨"sourceA", 0⟩

/-- W-D2-8: the second package has a different source receipt. -/
def secondReceipt : SourcePriceReceipt := ⟨"sourceB", 0⟩

/-- W-D2-8: equal rank does not identify the admitted span or the
independently supplied source receipt. -/
theorem WD2_8_equal_rank_different_span_receipt :
    xOnlyPresentation.accessRank = 1 ∧
      yOnlyPresentation.accessRank = 1 ∧
      xOnlyPresentation.accessSpace ≠ yOnlyPresentation.accessSpace ∧
      firstReceipt ≠ secondReceipt := by
  refine ⟨WD2_8_equal_rank.1, WD2_8_equal_rank.2, ?_, ?_⟩
  · intro h
    have hy : yProbe ∈ yOnlyPresentation.accessSpace := by
      apply Submodule.subset_span
      exact ⟨(0 : Fin 1), rfl⟩
    rw [← h] at hy
    have hs : yProbe ∈ ℚ ∙ xProbe := by
      simpa [LinearAccess.accessSpace, xOnlyPresentation] using hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
    have h0 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![1, 0])) hc
    have h1 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![0, 1])) hc
    norm_num [xProbe, yProbe] at h0 h1
  · intro h
    have hh := congrArg SourcePriceReceipt.source h
    change "sourceA" = "sourceB" at hh
    exact (by decide : ("sourceA" : String) ≠ "sourceB") hh

/-- The two coordinate probes span every functional on rational two-space. -/
theorem coordinate_accessSpace_top : coordinatePresentation.accessSpace = ⊤ := by
  apply top_unique
  intro f _
  have hx : xProbe ∈ coordinatePresentation.accessSpace := by
    apply Submodule.subset_span
    exact ⟨(show coordinatePresentation.Probe from (0 : Fin 2)),
      by simp [coordinatePresentation]⟩
  have hy : yProbe ∈ coordinatePresentation.accessSpace :=
    WD2_1_target_identifiability.2
  have hf : f = f (![1, 0]) • xProbe + f (![0, 1]) • yProbe := by
    apply LinearMap.ext
    intro v
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) +
        v 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext i
      fin_cases i
      · change v 0 = v 0 * 1 + v 1 * 0
        ring
      · change v 1 = v 0 * 0 + v 1 * 1
        ring
    calc
      f v = f (v 0 • (![1, 0] : Fin 2 → ℚ) +
          v 1 • (![0, 1] : Fin 2 → ℚ)) := congrArg f hv
      _ = (f (![1, 0]) • xProbe + f (![0, 1]) • yProbe) v := by
        rw [map_add, map_smul, map_smul]
        simp [xProbe, yProbe, smul_eq_mul, mul_comm]
  rw [hf]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)

/-- W-D2-1 claim 2: the sum, coordinate, and repeated presentations have
access ranks one, two, and one respectively. -/
theorem WD2_1_access_ranks :
    sumPresentation.accessRank = 1 ∧
      coordinatePresentation.accessRank = 2 ∧
      repeatedPresentation.accessRank = 1 := by
  have hsum : sumProbe ≠ 0 := by
    intro h
    have hh := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (![1, 0])) h
    norm_num [sumProbe, xProbe, yProbe] at hh
  refine ⟨?_, ?_, ?_⟩
  · change Module.finrank ℚ sumPresentation.accessSpace = 1
    have h : sumPresentation.accessSpace = ℚ ∙ sumProbe := by
      simp [LinearAccess.accessSpace, sumPresentation]
    rw [h, finrank_span_singleton hsum]
  · change Module.finrank ℚ coordinatePresentation.accessSpace = 2
    rw [coordinate_accessSpace_top, finrank_top, Subspace.dual_finrank_eq]
    simp
  · change Module.finrank ℚ repeatedPresentation.accessSpace = 1
    have h : repeatedPresentation.accessSpace = ℚ ∙ xProbe := by
      simp [LinearAccess.accessSpace, repeatedPresentation]
    rw [h, finrank_span_singleton xProbe_ne_zero]

end AccessRank.Witnesses
