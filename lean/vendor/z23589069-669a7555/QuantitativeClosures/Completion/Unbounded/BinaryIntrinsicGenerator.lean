import QuantitativeClosures.Completion.Unbounded.BinaryProductPositive
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory Filter Topology
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The actual independent flip generator on the original probability L2. -/
def generator (a b : ℝ) : ((Fin 4) →₂[FourStateProbability.μ] ℝ) →L[ℝ]
    ((Fin 4) →₂[FourStateProbability.μ] ℝ) :=
  a • (1-L2operator 0 1)+b • (1-L2operator 1 0)

theorem generator_action (a b : ℝ) (v : Vec) :
    generator a b (FourStateProbability.observable v)=
    FourStateProbability.observable (synth ![0,a*coeff v 1,b*coeff v 2,(a+b)*coeff v 3]) := by
  change a • (FourStateProbability.observable v-L2operator 0 1 (FourStateProbability.observable v))+
    b • (FourStateProbability.observable v-L2operator 1 0 (FourStateProbability.observable v))=_
  rw [L2operator_action,L2operator_action]
  change a • (FourStateProbability.observableLinear v-FourStateProbability.observableLinear (action 0 1 v))+
    b • (FourStateProbability.observableLinear v-FourStateProbability.observableLinear (action 1 0 v))=_
  rw [← map_sub,← map_sub,← map_smul,← map_smul,← map_add]
  apply congrArg FourStateProbability.observableLinear
  funext i
  fin_cases i <;> simp [action,kernel,synth,coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ] <;> ring

theorem generator_selfAdjoint (a b : ℝ) : IsSelfAdjoint (generator a b) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  obtain ⟨v,rfl⟩ := observable_surjective f
  obtain ⟨w,rfl⟩ := observable_surjective g
  change inner ℝ (generator a b (FourStateProbability.observable v)) (FourStateProbability.observable w)=
    inner ℝ (FourStateProbability.observable v) (generator a b (FourStateProbability.observable w))
  rw [generator_action,generator_action,FourStateProbability.observable_inner,FourStateProbability.observable_inner]
  conv_lhs => arg 2; rw [← reconstruct w]
  conv_rhs => arg 1; rw [← reconstruct v]
  rw [inner_synth,inner_synth]
  simp [Fin.sum_univ_succ]
  ring

theorem generator_positive (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : (generator a b).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨generator_selfAdjoint a b,?_⟩
  intro f
  obtain ⟨v,rfl⟩ := observable_surjective f
  change 0 ≤ inner ℝ (generator a b (FourStateProbability.observable v)) (FourStateProbability.observable v)
  rw [generator_action,FourStateProbability.observable_inner]
  conv_rhs => arg 2; rw [← reconstruct v]
  rw [inner_synth]
  simp [Fin.sum_univ_succ]
  nlinarith [mul_nonneg ha (sq_nonneg (coeff v 1)),mul_nonneg hb (sq_nonneg (coeff v 2)),
    mul_nonneg (add_nonneg ha hb) (sq_nonneg (coeff v 3))]

def generatorGraph (a b : ℝ) : ((Fin 4) →₂[FourStateProbability.μ] ℝ) →ₗ.[ℝ]
    ((Fin 4) →₂[FourStateProbability.μ] ℝ) := (generator a b).toPMap ⊤

theorem generatorGraph_selfAdjoint (a b : ℝ) : IsSelfAdjoint (generatorGraph a b) := by
  change ((generator a b).toPMap ⊤).adjoint=(generator a b).toPMap ⊤
  rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense (generator a b) (by simp)]
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (generator_selfAdjoint a b)]

theorem generatorGraph_positive (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : Positive (generatorGraph a b) := by
  intro f
  change 0 ≤ Inner.inner ℝ (f:((Fin 4) →₂[FourStateProbability.μ] ℝ)) (generator a b f)
  exact (generator_positive a b ha hb).re_inner_nonneg_right f

/-- Smooth real-time curve, used only with earned eventual equality on the positive filter. -/
def smoothOrbit (a b : ℝ) (v : Vec) (t : ℝ) : (Fin 4) →₂[FourStateProbability.μ] ℝ :=
  FourStateProbability.walshL2 (WithLp.toLp 2
    (![coeff v 0,Real.exp (-a*t)*coeff v 1,Real.exp (-b*t)*coeff v 2,
      Real.exp (-(a+b)*t)*coeff v 3]:Vec))

theorem smoothOrbit_zero (a b : ℝ) (v : Vec) : smoothOrbit a b v 0=FourStateProbability.observable v := by
  simp only [smoothOrbit,mul_zero,Real.exp_zero,one_mul]
  change FourStateProbability.observable (synth ![coeff v 0,coeff v 1,coeff v 2,coeff v 3])=_
  rw [show (![coeff v 0,coeff v 1,coeff v 2,coeff v 3]:Vec)=coeff v from by funext i; fin_cases i <;> rfl,reconstruct]

theorem smoothOrbit_derivative (a b : ℝ) (v : Vec) :
    HasDerivAt (smoothOrbit a b v) (-generator a b (FourStateProbability.observable v)) 0 := by
  have hd : HasDerivAt (fun t : ℝ =>
    (![coeff v 0,Real.exp (-a*t)*coeff v 1,Real.exp (-b*t)*coeff v 2,
      Real.exp (-(a+b)*t)*coeff v 3]:Vec))
    ![0,-a*coeff v 1,-b*coeff v 2,-(a+b)*coeff v 3] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const 0 _
    · convert (((hasDerivAt_id 0).const_mul (-a)).exp.mul_const (coeff v 1)) using 1 <;> simp
    · convert (((hasDerivAt_id 0).const_mul (-b)).exp.mul_const (coeff v 2)) using 1 <;> simp
    · convert (((hasDerivAt_id 0).const_mul (-(a+b))).exp.mul_const (coeff v 3)) using 1 <;> simp
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap
  have hh := FourStateProbability.walshL2.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (E.hasFDerivAt.comp_hasDerivAt 0 hd)
  change HasDerivAt (smoothOrbit a b v) _ 0 at hh
  convert hh using 1
  rw [generator_action]
  change -FourStateProbability.observableLinear (synth ![0,a*coeff v 1,b*coeff v 2,(a+b)*coeff v 3])=
    FourStateProbability.observableLinear (synth ![0,-a*coeff v 1,-b*coeff v 2,-(a+b)*coeff v 3])
  rw [← map_neg]
  congr 1
  funext i
  simp [synth]
  ring

theorem intrinsic_generator_forward (a b : ℝ) (f : (Fin 4) →₂[FourStateProbability.μ] ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • ((semigroup a b).operators (Real.toNNReal t) f-f))
      (𝓝[>] 0) (𝓝 (-generator a b f)) := by
  obtain ⟨v,rfl⟩ := observable_surjective f
  have hh := (smoothOrbit_derivative a b v).tendsto_slope_zero_right
  rw [smoothOrbit_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0<t := ht
  congr 2
  simp only [zero_add]
  change smoothOrbit a b v t=L2operator (decay a (Real.toNNReal t)) (decay b (Real.toNNReal t)) (FourStateProbability.observable v)
  rw [L2operator_action,walsh_action]
  unfold smoothOrbit decay
  rw [Real.coe_toNNReal t ht0.le]
  rw [← Real.exp_add]
  change FourStateProbability.observable (synth ![coeff v 0,Real.exp (-a*t)*coeff v 1,Real.exp (-b*t)*coeff v 2,Real.exp (-(a+b)*t)*coeff v 3])=_
  congr 2
  congr 1
  ring

/-- BOTH original full-filter intrinsic graph directions, including zero rates. -/
theorem intrinsic_generator_graph (a b : ℝ) :
    (semigroup a b).generatorGraph=realNegativeGeneratorGraph (generatorGraph a b) := by
  ext p
  change Tendsto _ (𝓝[>] 0) (𝓝 p.2) ↔ _
  constructor
  · intro h
    have hv := tendsto_nhds_unique h (intrinsic_generator_forward a b p.1)
    exact ⟨by trivial,hv⟩
  · rintro ⟨hf,hv⟩
    rw [hv]
    exact intrinsic_generator_forward a b p.1
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
