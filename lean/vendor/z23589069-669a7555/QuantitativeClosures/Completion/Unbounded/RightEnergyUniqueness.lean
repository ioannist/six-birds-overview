import QuantitativeClosures.Completion.Unbounded.SemigroupRightDerivative

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The constructed heat has earned structural C0 laws, not supplied dynamics fields. -/
def originalHeatSemigroup (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) : StrongSemigroup H where
  operators := heatOperator (resolvent L hL hp)
  at_zero := heatOperator_zero _
  add_time := heatOperator_mul _ (resolvent_positive L hL hp) (resolvent_contraction L hL hp)
  strong_continuity := heatOperator_strong_continuous _ (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp)

theorem originalHeatSemigroup_generator (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) : (originalHeatSemigroup L hL hp).generatorGraph=negativeGeneratorGraph L := by
  ext p
  change Tendsto (fun t : ℝ => t⁻¹ • (heatReal (resolvent L hL hp) t p.1-p.1))
    (𝓝[>] 0) (𝓝 p.2) ↔ ∃ hf : p.1 ∈ L.domain, p.2 = -L ⟨p.1,hf⟩
  have he := original_generator_right_derivative_iff L hL hp p.1 (-p.2)
  simp only [neg_neg] at he
  rw [he]
  constructor
  · rintro ⟨hf,hv⟩
    exact ⟨hf, by rw [hv, neg_neg]⟩
  · rintro ⟨hf,hv⟩
    exact ⟨hf, by rw [hv, neg_neg]⟩

/-- Positivity fences squared orbit distance using right derivatives only. -/
theorem positive_generator_unique_on_domain (U V : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hp : Positive L) (hU : U.generatorGraph=negativeGeneratorGraph L)
    (hV : V.generatorGraph=negativeGeneratorGraph L) (f : L.domain) (T : ℝ≥0) :
    U.operators T f=V.operators T f := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let w : ℝ → H := fun s => U.realOperator s f-V.realOperator s f
  let d : ℝ → H := fun s => -(U.realOperator s (L f)-V.realOperator s (L f))
  have hw : Continuous w :=
    ((U.strong_continuity f).comp continuous_real_toNNReal).sub
      ((V.strong_continuity f).comp continuous_real_toNNReal)
  have hder : ∀ s : ℝ, 0≤s → HasDerivWithinAt w (d s) (Set.Ici s) s := by
    intro s hs
    obtain ⟨hu,hua⟩ := supplied_domain_return U L hU (Real.toNNReal s) f
    obtain ⟨hv,hva⟩ := supplied_domain_return V L hV (Real.toNNReal s) f
    have hu' := supplied_orbit_right_derivative U L hU f s hs hu
    have hv' := supplied_orbit_right_derivative V L hV f s hs hv
    change L ⟨U.realOperator s f,hu⟩=U.realOperator s (L f) at hua
    rw [hua] at hu'
    change L ⟨V.realOperator s f,hv⟩=V.realOperator s (L f) at hva
    rw [hva] at hv'
    convert hu'.sub hv' using 1 <;> simp only [w,d,StrongSemigroup.realOperator,neg_sub_neg,neg_sub]
  have hbound : ∀ s : ℝ, 0≤s → 2*inner ℝ (w s) (d s) ≤ 0 := by
    intro s hs
    obtain ⟨hu,hua⟩ := supplied_domain_return U L hU (Real.toNNReal s) f
    obtain ⟨hv,hva⟩ := supplied_domain_return V L hV (Real.toNNReal s) f
    let u : L.domain := ⟨U.realOperator s f,hu⟩
    let v : L.domain := ⟨V.realOperator s f,hv⟩
    have he : L (u-v)=U.realOperator s (L f)-V.realOperator s (L f) := by
      rw [L.map_sub]; exact congrArg₂ (·-·) hua hva
    have hz := hp (u-v)
    change 0≤(inner ℂ (w s) (L (u-v))).re at hz
    rw [he] at hz
    change 2*inner ℝ (w s) (-(U.realOperator s (L f)-V.realOperator s (L f)))≤0
    rw [real_inner_eq_re_inner ℂ, inner_neg_right, map_neg]
    change 0≤RCLike.re (inner ℂ (w s) (U.realOperator s (L f)-V.realOperator s (L f))) at hz
    linarith
  have hzero : w 0=0 := by simp [w]
  have hfence := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s => ‖w s‖^2) (f' := fun s => 2*inner ℝ (w s) (d s))
    (a := 0) (b := (T : ℝ)) (hw.norm.pow 2).continuousOn
    (fun s hs => (hder s hs.1).norm_sq) (B := fun _ => 0) (B' := fun _ => 0)
    (by simp [hzero]) continuous_const.continuousOn
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun s hs => hbound s hs.1)
  have ht := hfence (show (T : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) from ⟨T.property,le_rfl⟩)
  have hn : ‖w (T : ℝ)‖=0 := by nlinarith [norm_nonneg (w (T : ℝ))]
  have hz := norm_eq_zero.mp hn
  simpa only [w, StrongSemigroup.realOperator, Real.toNNReal_coe, sub_eq_zero] using hz

/-- Dense original domain extends the right-energy equality to every vector. -/
theorem positive_generator_unique (U V : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hU : U.generatorGraph=negativeGeneratorGraph L)
    (hV : V.generatorGraph=negativeGeneratorGraph L) (T : ℝ≥0) :
    U.operators T=V.operators T := by
  have he : (fun f : H => U.operators T f)=(fun f : H => V.operators T f) :=
    (U.operators T).continuous.ext_on hL.dense_domain (V.operators T).continuous
      (fun f hf => positive_generator_unique_on_domain U V L hp hU hV ⟨f,hf⟩ T)
  exact ContinuousLinearMap.ext (fun f => congrFun he f)

/-- The original supplied C0 dynamics is identified, without supplying this equality. -/
theorem supplied_semigroup_eq_heat (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) :
    U.operators t=heatOperator (resolvent L hL hp) t :=
  positive_generator_unique U (originalHeatSemigroup L hL hp) L hL hp hg
    (originalHeatSemigroup_generator L hL hp) t

/-- The contraction is a consequence for the supplied dynamics, not an input. -/
theorem supplied_semigroup_contraction (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) : ‖U.operators t‖≤1 := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact heatOperator_contraction _ (resolvent_positive L hL hp) (resolvent_contraction L hL hp) t

end QuantitativeClosures.Completion.Unbounded
