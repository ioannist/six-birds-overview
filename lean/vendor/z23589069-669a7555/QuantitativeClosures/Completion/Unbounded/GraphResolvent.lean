import QuantitativeClosures.Completion.Unbounded.Resolvent

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded two-sided inverse of the actual unbounded shifted graph, with
both domain and value identities. -/
def HasGraphResolvent (L : H →ₗ.[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : H →L[ℂ] H, ∃ hR : ∀ g : H, R g ∈ L.domain,
    (∀ g : H, L ⟨R g, hR g⟩ - z • R g = g) ∧
    (∀ f : L.domain, R (L f - z • (f : H)) = (f : H))

def graphSpectrum (L : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬HasGraphResolvent L z}

def graphResolventFactor (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (z : ℂ) : H →L[ℂ] H := 1 - (1+z) • resolvent L hL hp

theorem graph_shift_resolvent (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (z : ℂ) (g : H) :
    L ⟨resolvent L hL hp g, resolvent_domain L hL hp g⟩ - z • resolvent L hL hp g =
      graphResolventFactor L hL hp z g := by
  rw [resolvent_generator]
  simp only [graphResolventFactor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, add_smul, one_smul]
  abel

theorem graph_shift_factor (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (z : ℂ) (f : L.domain) :
    L f - z • (f : H) = graphResolventFactor L hL hp z ((f : H)+L f) := by
  simp only [graphResolventFactor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, resolvent_shift, add_smul, one_smul]
  abel

/-- Full original-domain inverse equivalence, including z=-1. -/
theorem graphResolvent_iff_factor_isUnit (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (z : ℂ) :
    HasGraphResolvent L z ↔ IsUnit (graphResolventFactor L hL hp z) := by
  constructor
  · rintro ⟨R, hR, hr, hl⟩
    let B := resolvent L hL hp
    let K := graphResolventFactor L hL hp z
    have hBL : ∀ f : L.domain, B (L f) = (f : H)-B f := by
      intro f
      have he := resolvent_shift L hL hp f
      change B ((f : H)+L f) = (f : H) at he
      rw [map_add] at he
      exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)
    have hKR : K*R = B := by
      ext g
      have he := congrArg B (hr g)
      rw [map_sub, map_smul, hBL] at he
      change R g - B (R g) - z • B (R g) = B g at he
      change R g - (1+z) • B (R g) = B g
      simpa only [add_smul, one_smul, sub_sub] using he
    have hRK : R*K = B := by
      ext g
      have he := hl ⟨B g, resolvent_domain L hL hp g⟩
      rw [resolvent_generator] at he
      change R (g-B g-z • B g) = B g at he
      change R (g-(1+z) • B g) = B g
      simpa only [add_smul, one_smul, sub_sub] using he
    apply isUnit_iff_exists.mpr
    refine ⟨1+(1+z) • R, ?_, ?_⟩
    · rw [mul_add, mul_one, mul_smul_comm, hKR]
      change (1-(1+z) • B)+(1+z) • B = 1
      abel
    · rw [add_mul, one_mul, smul_mul_assoc, hRK]
      change (1-(1+z) • B)+(1+z) • B = 1
      abel
  · intro hK
    obtain ⟨Q, hKQ, hQK⟩ := isUnit_iff_exists.mp hK
    let R := resolvent L hL hp * Q
    have hR : ∀ g : H, R g ∈ L.domain := fun g => resolvent_domain L hL hp (Q g)
    refine ⟨R, hR, ?_, ?_⟩
    · intro g
      have he := graph_shift_resolvent L hL hp z (Q g)
      have hq := congrArg (fun T : H →L[ℂ] H => T g) hKQ
      change graphResolventFactor L hL hp z (Q g) = g at hq
      exact he.trans hq
    · intro f
      rw [graph_shift_factor L hL hp z f]
      have hq := congrArg (fun T : H →L[ℂ] H => T ((f : H)+L f)) hQK
      change Q (graphResolventFactor L hL hp z ((f : H)+L f)) = (f : H)+L f at hq
      change resolvent L hL hp (Q (graphResolventFactor L hL hp z ((f : H)+L f))) = (f : H)
      rw [hq, resolvent_shift]

theorem graphResolvent_neg_one (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    HasGraphResolvent L (-1) := by
  apply (graphResolvent_iff_factor_isUnit L hL hp (-1)).mpr
  simpa only [graphResolventFactor, add_neg_cancel, zero_smul, sub_zero] using isUnit_one

end QuantitativeClosures.Completion.Unbounded
