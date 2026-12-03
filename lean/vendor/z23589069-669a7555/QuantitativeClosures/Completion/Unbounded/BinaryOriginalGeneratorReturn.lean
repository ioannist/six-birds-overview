import QuantitativeClosures.Completion.Unbounded.BinaryIntrinsicGenerator
import QuantitativeClosures.Completion.Unbounded.BinarySharpIdempotence
import QuantitativeClosures.Completion.Unbounded.BinarySharpErasure
import QuantitativeClosures.Completion.Unbounded.RealCarrierDynamicsReturn
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.Completion
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

def physicalGenerator (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    FourStateProbability.physicalL2 →ₗ.[ℝ] FourStateProbability.physicalL2 :=
  realCarrierGenerator (semigroup a b) (generatorGraph a b)
    (generatorGraph_selfAdjoint a b) (generatorGraph_positive a b ha hb)
    (intrinsic_generator_graph a b) FourStateProbability.physicalL2
    FourStateProbability.physicalL2_closed
    (fun t f hf => L2operator_physical_invariant (decay a t) (decay b t) f hf)

/-- The same actual binary probability semigroup has the earned original partial generator. -/
theorem physicalGenerator_original (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    IsSelfAdjoint (physicalGenerator a b ha hb) ∧
    Positive (physicalGenerator a b ha hb) ∧
    (physicalSemigroup a b).generatorGraph=realNegativeGeneratorGraph (physicalGenerator a b ha hb) := by
  obtain ⟨hs,hp,_⟩ := realCarrierGenerator_selfAdjoint_positive (semigroup a b) (generatorGraph a b)
    (generatorGraph_selfAdjoint a b) (generatorGraph_positive a b ha hb)
    (intrinsic_generator_graph a b) FourStateProbability.physicalL2
    FourStateProbability.physicalL2_closed
    (fun t f hf => L2operator_physical_invariant (decay a t) (decay b t) f hf)
  exact ⟨hs,hp,realCarrierSemigroup_generator (semigroup a b) (generatorGraph a b)
    (generatorGraph_selfAdjoint a b) (generatorGraph_positive a b ha hb)
    (intrinsic_generator_graph a b) FourStateProbability.physicalL2
    FourStateProbability.physicalL2_closed
    (fun t f hf => L2operator_physical_invariant (decay a t) (decay b t) f hf)⟩

/-- Arbitrary scales: generator applicability and simultaneous sharp constants belong to ONE model. -/
theorem sharp_original_generator_and_constants (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ))
    (eta : ℝ) (he0 : 0<eta) (he : eta<1/2) :
    ∃ L : FourStateProbability.physicalL2 →ₗ.[ℝ] FourStateProbability.physicalL2,
      IsSelfAdjoint L ∧ Positive L ∧
      (physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).generatorGraph=realNegativeGeneratorGraph L ∧
      ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0-FourStateProbability.physicalP‖=eta ∧
      ‖((physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0)^2-
        (physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0‖=eta*(1-eta) ∧
      (∀ t : ℝ≥0, ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t‖=
        Real.exp (-retainedRate t0 eta*(t:ℝ))) ∧
      (∀ t : ℝ≥0, inner ℝ retainedUnit ((physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t retainedUnit)=
        (1-eta)^((t:ℝ)/(t0:ℝ))) := by
  obtain ⟨ha,hab⟩ := sharp_rates t0 ht0 eta he0 he
  obtain ⟨hs,hp,hg⟩ := physicalGenerator_original _ _ ha.le (ha.le.trans hab)
  obtain ⟨hc,hn,hi⟩ := sharp_original_probability_closure t0 ht0 eta he0 he
  exact ⟨physicalGenerator _ _ ha.le (ha.le.trans hab),hs,hp,hg,hc,
    sharp_original_probability_idempotence t0 ht0 eta he0 he,hn,hi⟩
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
