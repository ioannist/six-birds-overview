import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- Change to a dominated measure on the actual scalar L2 quotient. -/
def scalarL2RestrictionLinear (μ ν : Measure X) (hle : μ ≤ ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ where
  toFun v := (MemLp.mono_measure hle (Lp.memLp v)).toLp v
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(MemLp.mono_measure hle (Lp.memLp (u+v))).coeFn_toLp,
      (MemLp.mono_measure hle (Lp.memLp u)).coeFn_toLp,
      (MemLp.mono_measure hle (Lp.memLp v)).coeFn_toLp,
      (Lp.coeFn_add u v).filter_mono (ae_mono hle),
      Lp.coeFn_add ((MemLp.mono_measure hle (Lp.memLp u)).toLp u)
        ((MemLp.mono_measure hle (Lp.memLp v)).toLp v)] with x hsum hu hv huv hout
    simp only [hsum, huv, hout, Pi.add_apply, hu, hv]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(MemLp.mono_measure hle (Lp.memLp (a • v))).coeFn_toLp,
      (MemLp.mono_measure hle (Lp.memLp v)).coeFn_toLp,
      (Lp.coeFn_smul a v).filter_mono (ae_mono hle),
      Lp.coeFn_smul a ((MemLp.mono_measure hle (Lp.memLp v)).toLp v)] with x hsum hv hav hout
    simp only [RingHom.id_apply, hsum, hav, hout, Pi.smul_apply, hv]

theorem scalarL2RestrictionLinear_bound (μ ν : Measure X) (hle : μ ≤ ν) (v : Lp ℝ 2 ν) :
    ‖scalarL2RestrictionLinear μ ν hle v‖ ≤ ‖v‖ := by
  change ‖(MemLp.mono_measure hle (Lp.memLp v)).toLp v‖ ≤ ‖v‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp v).2.ne (eLpNorm_mono_measure v hle)

/-- Restriction is a genuine continuous linear contraction. -/
def scalarL2Restriction (μ ν : Measure X) (hle : μ ≤ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (scalarL2RestrictionLinear μ ν hle).mkContinuous 1 (fun v => by
    simpa only [one_mul] using scalarL2RestrictionLinear_bound μ ν hle v)

theorem scalarL2Restriction_toLp (μ ν : Measure X) (hle : μ ≤ ν)
    (h : X → ℝ) (hh : MemLp h 2 ν) (hm : MemLp h 2 μ) :
    scalarL2Restriction μ ν hle (hh.toLp h) = hm.toLp h := by
  apply Lp.ext
  exact (MemLp.mono_measure hle (Lp.memLp (hh.toLp h))).coeFn_toLp.trans
    ((hh.coeFn_toLp.filter_mono (ae_mono hle)).trans hm.coeFn_toLp.symm)

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]

theorem scalarL2Restriction_continuous (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hle : μ ≤ ν) (u : C(X, ℝ)) :
    scalarL2Restriction μ ν hle (ContinuousMap.toLp 2 ν ℝ u) = ContinuousMap.toLp 2 μ ℝ u := by
  apply Lp.ext
  exact (MemLp.mono_measure hle (Lp.memLp (ContinuousMap.toLp 2 ν ℝ u))).coeFn_toLp.trans
    (((u.coeFn_toLp (p := 2) (𝕜 := ℝ) ν).filter_mono (ae_mono hle)).trans
      (u.coeFn_toLp (p := 2) (𝕜 := ℝ) μ).symm)

end QuantitativeClosures.Completion.Unbounded
