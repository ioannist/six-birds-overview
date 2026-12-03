import QuantitativeClosures.Completion.Controls.BinaryFamilyCertificates
import QuantitativeClosures.Completion.Unbounded.BinaryOriginalGeneratorReturn
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.Completion Filter Topology
open scoped NNReal
set_option maxHeartbeats 1000000
theorem decay_atTop_zero (a : ℝ) (ha : 0<a) : Tendsto (decay a) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0=>(t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hh:=Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop ha ht)
  change Tendsto (fun t : ℝ≥0=>Real.exp (-a*(t:ℝ))) atTop (𝓝 0)
  simpa only [neg_mul,Function.comp_def] using hh
theorem original_eventual_erasure (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun t : ℝ≥0=>‖(physicalSemigroup a b).operators t‖) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ≥0=>max (decay a t) (decay b t)) atTop (𝓝 (0:ℝ)) := by
    simpa only [max_self] using (decay_atTop_zero a ha).max (decay_atTop_zero b hb)
  apply h.congr'
  exact Filter.Eventually.of_forall (fun t=>(Controls.BinaryDiagonal.original_all_rate_certificates a b ha.le hb.le t).1.symm)
theorem conserved_original_alltime (b : ℝ) (hb : 0≤b) (t : ℝ≥0) :
    ‖(physicalSemigroup 0 b).operators t‖=1 ∧
    inner ℝ retainedUnit ((physicalSemigroup 0 b).operators t retainedUnit)=1 := by
  refine ⟨?_,?_⟩
  · rw [physicalSemigroup_norm 0 b (by norm_num) hb]
    simp
  · rw [retainedUnit_correlation]
    simp
theorem arbitrary_metastability_and_later_erasure (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ))
    (eta : ℝ) (he0 : 0<eta) (he1 : eta<1/2) :
    ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0-FourStateProbability.physicalP‖=eta ∧
    ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0‖=1-eta ∧
    Tendsto (fun t : ℝ≥0=>‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t‖) atTop (𝓝 0) := by
  obtain ⟨ha,hab⟩:=sharp_rates t0 ht0 eta he0 he1
  obtain ⟨hc,hn,hi⟩:=sharp_original_probability_closure t0 ht0 eta he0 he1
  refine ⟨hc,?_,original_eventual_erasure _ _ ha (ha.trans_le hab)⟩
  rw [hn]
  exact (sharp_decay_at_scale t0 ht0 eta he0 he1).1
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
