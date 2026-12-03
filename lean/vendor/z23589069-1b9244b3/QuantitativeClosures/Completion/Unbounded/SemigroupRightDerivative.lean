import QuantitativeClosures.Completion.Unbounded.SuppliedSemigroup

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Translate the actual initial right quotient using only the semigroup law. -/
theorem supplied_orbit_right_derivative (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hg : U.generatorGraph = negativeGeneratorGraph L) (f : H) (s : ℝ) (hs : 0≤s)
    (hf : U.realOperator s f ∈ L.domain) :
    HasDerivWithinAt (fun t : ℝ => U.realOperator t f)
      (-L ⟨U.realOperator s f,hf⟩) (Set.Ici s) s := by
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  have hd := supplied_generator_forward U L hg ⟨U.realOperator s f,hf⟩
  have ht : Tendsto (fun t : ℝ => t-s) (𝓝[>] s) (𝓝[>] 0) := by
    change Filter.map (fun t : ℝ => t-s) (𝓝[>] s) ≤ 𝓝[>] 0
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      (le_of_eq (Filter.map_add_right_nhdsGT (c := -s) (a := s)))
  apply (hd.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : s<t := ht
  have he : U.realOperator (t-s) (U.realOperator s f)=U.realOperator t f := by
    rw [← ContinuousLinearMap.mul_apply, ← U.realOperator_add (sub_nonneg.mpr hts.le) hs,
      sub_add_cancel]
  simp only [Function.comp_def, he, slope, vsub_eq_sub]

end QuantitativeClosures.Completion.Unbounded
