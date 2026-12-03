import Mathlib
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open Filter Topology
open scoped NNReal
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A uniformly bounded family converges strongly everywhere once it converges
on the dense actual range. This has no separability or countable-basis premise. -/
theorem strong_limit_of_dense_range (D : ι → H →L[𝕜] H) (K : ℝ≥0)
    (hn : ∀ i, ‖D i‖≤(K : ℝ)) (B : H →L[𝕜] H) (hd : DenseRange B) (l : Filter ι)
    (hlim : ∀ g, Tendsto (fun i => D i (B g)) l (𝓝 0)) (f : H) :
    Tendsto (fun i => D i f) l (𝓝 0) := by
  have he : Equicontinuous (fun i => (D i : H → H)) :=
    (LipschitzWith.uniformEquicontinuous _ K (fun i => (D i).lipschitz.weaken
      (by exact_mod_cast hn i))).equicontinuous
  have hc : IsClosed {x : H | Tendsto (fun i => D i x) l (𝓝 0)} :=
    he.isClosed_setOf_tendsto (continuous_const : Continuous (fun _ : H => (0 : H)))
  have hs : Set.range B ⊆ {x : H | Tendsto (fun i => D i x) l (𝓝 0)} := by
    rintro _ ⟨g,rfl⟩
    exact hlim g
  exact closure_minimal hs hc (hd f)

end QuantitativeClosures.Completion.Unbounded
