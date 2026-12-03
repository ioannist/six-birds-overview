import QuantitativeClosures.Completion.Unbounded.ScalarSemigroup
import QuantitativeClosures.Completion.Unbounded.RootCalculus
import QuantitativeClosures.Completion.Unbounded.StrongLimits
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open scoped NNReal
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem resolvent_spectrum_bounds (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    spectrum ℝ B ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive B).mpr hp) hx,?_⟩
  exact (Real.le_norm_self x).trans ((IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx hp.isSelfAdjoint).trans hn)

def heatOperator (B : H →L[ℂ] H) (t : ℝ≥0) : H →L[ℂ] H :=
  if t=0 then 1 else cfc (heatProfile (t : ℝ)) B

@[simp] theorem heatOperator_zero (B : H →L[ℂ] H) : heatOperator B 0=1 := by simp [heatOperator]

theorem heatOperator_continuous_profile (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1)
    {t : ℝ≥0} (ht : t≠0) : ContinuousOn (heatProfile (t : ℝ)) (spectrum ℝ B) :=
  (heatProfile_continuousOn (by exact_mod_cast (pos_iff_ne_zero.mpr ht))).mono
    (resolvent_spectrum_bounds B hp hn)

theorem heatOperator_mul (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) (t s : ℝ≥0) :
    heatOperator B (t+s)=heatOperator B t*heatOperator B s := by
  by_cases ht : t=0
  · simp [ht]
  by_cases hs : s=0
  · simp [hs]
  have hts : t+s≠0 := ne_of_gt (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr ht) s.property)
  simp only [heatOperator,if_neg ht,if_neg hs,if_neg hts,NNReal.coe_add]
  have hfun : heatProfile ((t:ℝ)+(s:ℝ))=fun x => heatProfile (t:ℝ) x*heatProfile (s:ℝ) x :=
    funext (heatProfile_mul _ _)
  rw [hfun,cfc_mul _ _ B (heatOperator_continuous_profile B hp hn ht)
    (heatOperator_continuous_profile B hp hn hs)]

theorem heatOperator_positive (B : H →L[ℂ] H) (t : ℝ≥0) : (heatOperator B t).IsPositive := by
  by_cases ht : t=0
  · simp [ht]
  · apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
    simp only [heatOperator,if_neg ht]
    exact cfc_nonneg (fun x _ => heatProfile_nonneg _ x)

theorem heatOperator_contraction (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) (t : ℝ≥0) :
    ‖heatOperator B t‖≤1 := by
  by_cases ht : t=0
  · simp only [ht,heatOperator_zero]
    exact ContinuousLinearMap.norm_id_le
  · simp only [heatOperator,if_neg ht]
    apply norm_cfc_le zero_le_one
    intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (heatProfile_nonneg _ _)]
    exact heatProfile_le_one t.property (resolvent_spectrum_bounds B hp hn hx)

theorem heatOperator_weighted_bound (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) (t : ℝ≥0) :
    ‖(heatOperator B t-1)*B‖≤(t : ℝ) := by
  by_cases ht : t=0
  · simp [ht]
  have hc := heatOperator_continuous_profile B hp hn ht
  have hh : (heatOperator B t-1)*B=cfc (fun x : ℝ => (heatProfile (t:ℝ) x-1)*x) B := by
    rw [cfc_mul (fun x : ℝ => heatProfile (t:ℝ) x-1) (fun x : ℝ => x) B (hc.sub continuousOn_const) continuousOn_id,
      cfc_sub (heatProfile (t:ℝ)) (fun _ : ℝ => 1) B hc continuousOn_const,cfc_const (1:ℝ) B hp.isSelfAdjoint,cfc_id' ℝ B hp.isSelfAdjoint]
    simp only [heatOperator,if_neg ht,map_one]
  rw [hh]
  apply norm_cfc_le t.property
  intro x hx
  have hxb := resolvent_spectrum_bounds B hp hn hx
  have hf := heatProfile_le_one t.property hxb
  have hb := heatProfile_weighted_bound t.property hxb
  have hneg : heatProfile (t:ℝ) x-1≤0 := sub_nonpos.mpr hf
  have heq : |(heatProfile (t:ℝ) x-1)*x|=x*(1-heatProfile (t:ℝ) x) := by
    rw [abs_mul,abs_of_nonpos hneg,abs_of_nonneg hxb.1]
    ring
  change |(heatProfile (t:ℝ) x-1)*x|≤(t:ℝ)
  rw [heq]
  exact hb.2

/-- Strong continuity at zero is derived on every vector from the dense
resolvent range; uniform convergence of heat profiles to one is not assumed. -/
theorem heatOperator_strong_zero (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) (f : H) : Tendsto (fun t : ℝ≥0 => heatOperator B t f) (𝓝 0) (𝓝 f) := by
  have hd : DenseRange B := selfAdjoint_dense_range B hi hp.isSelfAdjoint
  have hbound : ∀ t : ℝ≥0, ‖heatOperator B t-1‖≤(2 : ℝ) := by
    intro t
    have hh := norm_sub_le (heatOperator B t) (1 : H →L[ℂ] H)
    have h1 : ‖(1 : H →L[ℂ] H)‖≤1 := ContinuousLinearMap.norm_id_le
    linarith [heatOperator_contraction B hp hn t]
  have hlim : ∀ g : H, Tendsto (fun t : ℝ≥0 => (heatOperator B t-1) (B g)) (𝓝 0) (𝓝 0) := by
    intro g
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)*‖g‖) (𝓝 0) (𝓝 0) := by
      convert (NNReal.continuous_coe.continuousAt.tendsto.mul_const ‖g‖) using 1 <;> simp
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ htop
    intro t
    have hh := ((heatOperator B t-1)*B).le_opNorm g
    exact hh.trans (mul_le_mul_of_nonneg_right (heatOperator_weighted_bound B hp hn t) (norm_nonneg g))
  have hh := strong_limit_of_dense_range (fun t : ℝ≥0 => heatOperator B t-1) 2 hbound B hd (𝓝 0) hlim f
  have ha := hh.add_const f
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_add_cancel,zero_add] using ha

end QuantitativeClosures.Completion.Unbounded
