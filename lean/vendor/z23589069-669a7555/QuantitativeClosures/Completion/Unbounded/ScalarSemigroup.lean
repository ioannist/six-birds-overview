import Mathlib
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open Filter Topology

/-- Resolvent-coordinate heat function. Its zero value at positive time is
essential; the identity at time zero is handled at the operator level. -/
def heatProfile (t x : ℝ) : ℝ := if x=0 then 0 else Real.exp (-t*(x⁻¹-1))

@[simp] theorem heatProfile_zero (t : ℝ) : heatProfile t 0=0 := by simp [heatProfile]

theorem heatProfile_pos (t : ℝ) {x : ℝ} (hx : x≠0) : 0<heatProfile t x := by
  simp only [heatProfile,if_neg hx]
  exact Real.exp_pos _

theorem heatProfile_nonneg (t x : ℝ) : 0≤heatProfile t x := by
  by_cases hx : x=0
  · simp [hx]
  · exact (heatProfile_pos t hx).le

theorem heatProfile_mul (t s x : ℝ) : heatProfile (t+s) x=heatProfile t x*heatProfile s x := by
  by_cases hx : x=0
  · simp [hx]
  · simp only [heatProfile,if_neg hx,← Real.exp_add]
    congr 1
    ring

theorem heatProfile_le_one {t x : ℝ} (ht : 0≤t) (hx : x ∈ Set.Icc 0 1) : heatProfile t x≤1 := by
  by_cases hz : x=0
  · simp [hz]
  · have hp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hz)
    have hi : 1≤x⁻¹ := (one_le_inv₀ hp).mpr hx.2
    simp only [heatProfile,if_neg hz,Real.exp_le_one_iff]
    simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr hi))

/-- The weighted estimate that permits strong, rather than uniform, continuity
on the dense range of the original resolvent. -/
theorem heatProfile_weighted_bound {t x : ℝ} (ht : 0≤t) (hx : x ∈ Set.Icc 0 1) :
    0≤x*(1-heatProfile t x) ∧ x*(1-heatProfile t x)≤t := by
  refine ⟨mul_nonneg hx.1 (sub_nonneg.mpr (heatProfile_le_one ht hx)),?_⟩
  by_cases hz : x=0
  · simpa [hz] using ht
  · have he := Real.add_one_le_exp (-t*(x⁻¹-1))
    have hm := mul_le_mul_of_nonneg_left he hx.1
    have hi : x*x⁻¹=1 := mul_inv_cancel₀ hz
    simp only [heatProfile,if_neg hz]
    nlinarith [mul_nonneg ht hx.1]

/-- The elementary tangent inequality used in the form-energy Jensen return.
It is proved in actual real scalar calculus, including the zero endpoint. -/
theorem heatProfile_energy_tangent {t δ x : ℝ} (ht : 0≤t) (hx : x ∈ Set.Icc 0 1) :
    Real.exp (-t*δ)*((1+t*δ)*x-t*(1-x))≤x*heatProfile t x := by
  by_cases hz : x=0
  · simp only [hz,heatProfile_zero,mul_zero,sub_zero,one_mul,zero_sub]
    simpa only [mul_one] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-t*δ)).le (neg_nonpos.mpr ht)
  · have he := Real.add_one_le_exp (t*δ-t*(x⁻¹-1))
    have hm := mul_le_mul_of_nonneg_left he (mul_nonneg hx.1 (Real.exp_pos (-t*δ)).le)
    have hi : x*x⁻¹=1 := mul_inv_cancel₀ hz
    have hh : Real.exp (-t*δ)*Real.exp (t*δ-t*(x⁻¹-1))=Real.exp (-t*(x⁻¹-1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hl : x*Real.exp (-t*δ)*(t*δ-t*(x⁻¹-1)+1)=
        Real.exp (-t*δ)*((1+t*δ)*x-t*(1-x)) := by
      field_simp
      ring
    calc
      _ = x*Real.exp (-t*δ)*(t*δ-t*(x⁻¹-1)+1) := hl.symm
      _ ≤ x*Real.exp (-t*δ)*Real.exp (t*δ-t*(x⁻¹-1)) := hm
      _ = _ := by rw [mul_assoc,hh]; simp only [heatProfile,if_neg hz]

theorem heatProfile_continuousAt {t x : ℝ} (hx : x≠0) : ContinuousAt (heatProfile t) x := by
  have hh : ContinuousAt (fun y : ℝ => Real.exp (-t*(y⁻¹-1))) x := Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul ((continuousAt_id.inv₀ hx).sub continuousAt_const))
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact if_neg hy

theorem heatProfile_right_limit {t : ℝ} (ht : 0<t) :
    Tendsto (heatProfile t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hs : Tendsto (fun x : ℝ => x⁻¹-1) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hi
  have hm : Tendsto (fun x : ℝ => -t*(x⁻¹-1)) (𝓝[>] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hs
  have he := Real.tendsto_exp_atBot.comp hm
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (if_neg (ne_of_gt hx)).symm

theorem heatProfile_continuousOn {t : ℝ} (ht : 0<t) : ContinuousOn (heatProfile t) (Set.Icc 0 1) := by
  intro x hx
  by_cases hz : x=0
  · subst x
    apply (continuousWithinAt_Icc_iff_Ici (by norm_num : (0:ℝ)<1)).mpr
    apply continuousWithinAt_Ioi_iff_Ici.mp
    simpa only [ContinuousWithinAt,heatProfile_zero] using heatProfile_right_limit ht
  · exact (heatProfile_continuousAt hz).continuousWithinAt

/-- A quadratic remainder bound obtained directly from the two exponential
tangent inequalities; sufficient for the dense-range generator limit. -/
theorem exponential_negative_remainder {u : ℝ} (hu : 0≤u) :
    0≤u-(1-Real.exp (-u)) ∧ u-(1-Real.exp (-u))≤u^2 := by
  have hlo := Real.add_one_le_exp (-u)
  have hhi := Real.add_one_le_exp u
  have hm := mul_le_mul_of_nonneg_right hhi (Real.exp_pos (-u)).le
  have he : Real.exp u*Real.exp (-u)=1 := by rw [← Real.exp_add]; simp
  rw [he] at hm
  have hr : 1-Real.exp (-u)≤u := by linarith
  have hb := mul_le_mul_of_nonneg_left hr hu
  constructor <;> nlinarith

end QuantitativeClosures.Completion.Unbounded
