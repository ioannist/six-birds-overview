import QuantitativeClosures.Completion.Unbounded.RightEnergyUniqueness

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong continuity plus a uniform contraction controls a moving vector. -/
theorem contraction_moving_vector_limit {ι : Type*} (l : Filter ι)
    (A : ι → H →L[ℂ] H) (a : ι → H) (v w : H)
    (hb : ∀ i, ‖A i‖≤1) (ha : Tendsto a l (𝓝 v))
    (hv : Tendsto (fun i => A i v) l (𝓝 w)) :
    Tendsto (fun i => A i (a i)) l (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hqa : Tendsto (fun i => ‖a i-v‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (ha.sub_const v).norm
  have hqv : Tendsto (fun i => ‖A i v-w‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hv.sub_const w).norm
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hqa.add hqv)
  intro i
  have he : A i (a i)-w=A i (a i-v)+(A i v-w) := by rw [map_sub]; abel
  rw [he]
  have hnorm : ‖A i (a i-v)‖≤‖a i-v‖ :=
    ((A i).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb i) (norm_nonneg (a i-v)))
  exact (norm_add_le _ _).trans (add_le_add hnorm le_rfl)

/-- Both sides of the physical-time derivative are earned after dynamics identification. -/
theorem supplied_orbit_derivative (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (f : L.domain) (s : ℝ) (hs : 0<s) :
    HasDerivAt (fun t : ℝ => U.realOperator t f) (-U.realOperator s (L f)) s := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · let q : ℝ → H := fun t => (s-t)⁻¹ • (U.realOperator (s-t) f-(f : H))
    have ht : Tendsto (fun t : ℝ => s-t) (𝓝[<] s) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa only [id_eq, sub_self] using
          (((continuous_const : Continuous (fun _ : ℝ => s)).sub continuous_id).continuousAt.tendsto (x := s)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (show t<s from ht)
    have hq : Tendsto q (𝓝[<] s) (𝓝 (-L f)) :=
      (supplied_generator_forward U L hg f).comp ht
    have hfixed : Tendsto (fun t : ℝ => U.realOperator t (-L f)) (𝓝[<] s)
        (𝓝 (U.realOperator s (-L f))) :=
      (((U.strong_continuity (-L f)).comp continuous_real_toNNReal).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hm := contraction_moving_vector_limit (𝓝[<] s) (fun t => U.realOperator t) q
      (-L f) (U.realOperator s (-L f))
      (fun t => supplied_semigroup_contraction U L hL hp hg (Real.toNNReal t)) hq hfixed
    have hevent : (fun t : ℝ => slope (fun t => U.realOperator t f) s t) =ᶠ[𝓝[<] s] (fun t => U.realOperator t (q t)) := by
      change ∀ᶠ t : ℝ in 𝓝[<] s, slope (fun t => U.realOperator t f) s t=U.realOperator t (q t)
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds] with t hts ht0
      have he : U.realOperator t (U.realOperator (s-t) f)=U.realOperator s f := by
        rw [← ContinuousLinearMap.mul_apply, ← U.realOperator_add ht0.le (sub_nonneg.mpr hts.le),
          add_sub_cancel]
      have hsm : U.realOperator t (q t)=(s-t)⁻¹ • (U.realOperator s f-U.realOperator t f) := by
        change U.realOperator t ((s-t)⁻¹ • (U.realOperator (s-t) f-(f : H)))=_
        have hm : U.realOperator t ((s-t)⁻¹ • (U.realOperator (s-t) f-(f : H)))=
            (s-t)⁻¹ • U.realOperator t (U.realOperator (s-t) f-(f : H)) :=
          ((U.realOperator t).restrictScalars ℝ).map_smul _ _
        rw [hm, map_sub, he]
      rw [hsm]
      have hi : (t-s)⁻¹=-(s-t)⁻¹ := by rw [← neg_sub s t, inv_neg]
      simp only [slope, vsub_eq_sub, hi, neg_smul, ← smul_neg, neg_sub]
    simpa only [map_neg] using hm.congr' hevent.symm
  · obtain ⟨hf,hval⟩ := supplied_domain_return U L hg (Real.toNNReal s) f
    have hd := supplied_orbit_right_derivative U L hg f s hs.le hf
    change L ⟨U.realOperator s f,hf⟩=U.realOperator s (L f) at hval
    rw [hval] at hd
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd.Ioi_of_Ici

end QuantitativeClosures.Completion.Unbounded
