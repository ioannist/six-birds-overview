import QuantitativeClosures.Completion.Unbounded.SuppliedSemigroup
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ORIGINAL generator value stays in any closed invariant physical carrier,
by the full positive-time quotient limit, before reconstructing its resolvent. -/
theorem supplied_generator_preserves_carrier (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hg : U.generatorGraph=negativeGeneratorGraph L)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W)
    (f : L.domain) (hf : (f:H) ∈ W) : L f ∈ W := by
  have hh : -L f ∈ W := hW.mem_of_tendsto (supplied_generator_forward U L hg f)
    (Filter.Eventually.of_forall (fun t => W.smul_mem (t⁻¹:ℝ)
      (W.sub_mem (hU (Real.toNNReal t) f hf) hf)))
  simpa only [neg_neg] using W.neg_mem hh

end QuantitativeClosures.Completion.Unbounded
