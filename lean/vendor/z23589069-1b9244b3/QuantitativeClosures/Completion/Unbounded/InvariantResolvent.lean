import QuantitativeClosures.Completion.Unbounded.ClosedRealCalculus
import QuantitativeClosures.Completion.Unbounded.SuppliedDynamicsReturns
import Mathlib.Topology.Homeomorph.Defs
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous injective spectral coordinate reconstructs the ORIGINAL operator;
closed-carrier preservation is earned by compact inversion and CFC composition. -/
theorem injective_cfc_carrier_return (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (u : C(spectrum ℝ B,ℝ)) (hu : Function.Injective u)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hT : ∀ f ∈ W, (cfcHom hB) u f ∈ W) : ∀ f ∈ W, B f ∈ W := by
  let T := (cfcHom hB) u
  let p : C(spectrum ℝ B,spectrum ℝ T) :=
    ⟨fun x => ⟨u x, by
      change u x ∈ spectrum ℝ ((cfcHom hB) u)
      rw [cfcHom_map_spectrum hB u]
      exact ⟨x,rfl⟩⟩,
      by fun_prop⟩
  have hpi : Function.Injective p := by
    intro x y h
    exact hu (congrArg Subtype.val h)
  have hps : Function.Surjective p := by
    intro y
    have hy := y.property
    change (y:ℝ) ∈ spectrum ℝ ((cfcHom hB) u) at hy
    have hy' : (y:ℝ) ∈ Set.range u := by simpa only [cfcHom_map_spectrum hB u] using hy
    obtain ⟨x,hx⟩ := hy'
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective p ⟨hpi,hps⟩
  have he : Continuous e := p.continuous
  let eh := e.toHomeomorphOfContinuousClosed he he.isClosedMap
  let v : C(spectrum ℝ T,ℝ) := ⟨fun y => (eh.symm y:ℝ), continuous_subtype_val.comp eh.symm.continuous⟩
  have hv : v.comp p=(ContinuousMap.id ℝ).restrict (spectrum ℝ B) := by
    ext x
    change ((eh.symm (eh x)):ℝ)=(x:ℝ)
    rw [eh.symm_apply_apply]
  have hc := cfcHom_comp hB u p (fun _ => rfl) v
  rw [hv,cfcHom_id] at hc
  intro f hf
  rw [hc]
  exact continuous_cfc_preserves_real_carrier T (cfcHom_predicate hB u)
    (W.restrictScalars ℝ) hW hT v f hf

/-- The actual positive-time heat profile is injective on [0,1], including zero. -/
theorem heatProfile_injective (a : ℝ) (ha : 0<a) :
    Set.InjOn (heatProfile a) (Set.Icc 0 1) := by
  intro x hx y hy h
  by_cases hx0 : x=0
  · subst x
    by_contra hy0
    have hp := heatProfile_pos a (Ne.symm hy0)
    rw [← h,heatProfile_zero] at hp
    exact lt_irrefl _ hp
  by_cases hy0 : y=0
  · subst y
    have hp := heatProfile_pos a hx0
    rw [h,heatProfile_zero] at hp
    exact (lt_irrefl _ hp).elim
  simp only [heatProfile,if_neg hx0,if_neg hy0] at h
  have he := Real.exp_injective h
  have hi : x⁻¹=y⁻¹ := by nlinarith
  exact inv_injective hi

/-- Actual invariant original dynamics earn preservation of its original shifted inverse. -/
theorem supplied_resolvent_preserves (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    ∀ f ∈ W, resolvent L hL hp f ∈ W := by
  let B := resolvent L hL hp
  have hpB := resolvent_positive L hL hp
  have hnB := resolvent_contraction L hL hp
  let u : C(spectrum ℝ B,ℝ) :=
    ⟨fun x => heatProfile 1 (x:ℝ), ((heatProfile_continuousOn (by norm_num : (0:ℝ)<1)).mono
      (resolvent_spectrum_bounds B hpB hnB)).restrict⟩
  apply injective_cfc_carrier_return B hpB.isSelfAdjoint u
    (by
      intro x y he
      apply Subtype.ext
      exact heatProfile_injective 1 (by norm_num)
        (resolvent_spectrum_bounds B hpB hnB x.property)
        (resolvent_spectrum_bounds B hpB hnB y.property) he) W hW
  intro f hf
  have ht := hU 1 f hf
  rw [supplied_semigroup_eq_heat U L hL hp hg] at ht
  change heatOperator B 1 f ∈ W at ht
  rw [heatOperator,if_neg (by norm_num : (1:ℝ≥0)≠0)] at ht
  simp only [NNReal.coe_one] at ht
  rw [cfc_apply (heatProfile 1) B hpB.isSelfAdjoint
    (heatOperator_continuous_profile B hpB hnB (by norm_num : (1:ℝ≥0)≠0))] at ht
  exact ht

end QuantitativeClosures.Completion.Unbounded
