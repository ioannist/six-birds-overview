import QuantitativeClosures.Completion.Unbounded.BinaryProductKernel
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Native L2 representatives are genuinely exhausted by the finite functions. -/
theorem observable_surjective : Function.Surjective FourStateProbability.observable := by
  intro f
  obtain ⟨a,ha⟩ := FourStateProbability.walshL2.surjective f
  exact ⟨FourStateHilbert.synthesis a,ha⟩

theorem L2operator_one (r s : ℝ) :
    L2operator r s (FourStateProbability.observable one)=FourStateProbability.observable one := by
  rw [L2operator_action,action_one]

theorem L2operator_positive (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : s∈Set.Icc 0 1)
    (f : (Fin 4) →₂[FourStateProbability.μ] ℝ) (hf : ∀ᵐ i ∂FourStateProbability.μ, 0≤f i) :
    ∀ᵐ i ∂FourStateProbability.μ, 0≤L2operator r s f i := by
  obtain ⟨v,rfl⟩ := observable_surjective f
  have hv : ∀ i,0≤v i := by
    have hh : ∀ᵐ i ∂FourStateProbability.μ, 0≤FourStateProbability.observable v i := hf
    have hh' : ∀ᵐ i ∂FourStateProbability.μ, 0≤v i := by
      filter_upwards [hh,FourStateProbability.observable_ae v] with i hi he
      simpa only [he] using hi
    exact (FourStateProbability.ae_uniform_iff _).mp hh'
  rw [L2operator_action]
  change ∀ᵐ i ∂FourStateProbability.μ, 0≤FourStateProbability.observable (action r s v) i
  filter_upwards [FourStateProbability.observable_ae (action r s v)] with i hi
  rw [hi]
  exact action_positive r s hr hs v hv i

theorem L2operator_selfAdjoint (r s : ℝ) : IsSelfAdjoint (L2operator r s) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  obtain ⟨v,rfl⟩ := observable_surjective f
  obtain ⟨w,rfl⟩ := observable_surjective g
  change Inner.inner ℝ (L2operator r s (FourStateProbability.observable v)) (FourStateProbability.observable w)=
    Inner.inner ℝ (FourStateProbability.observable v) (L2operator r s (FourStateProbability.observable w))
  rw [L2operator_action,L2operator_action,FourStateProbability.observable_inner,
    FourStateProbability.observable_inner]
  simp [action,kernel,FourState.inner,x,y,Fin.sum_univ_succ]
  ring

theorem L2operator_invariant (r s : ℝ) (f : (Fin 4) →₂[FourStateProbability.μ] ℝ) :
    ∫ i, L2operator r s f i ∂FourStateProbability.μ=∫ i, f i ∂FourStateProbability.μ := by
  obtain ⟨v,rfl⟩ := observable_surjective f
  rw [L2operator_action]
  calc
    _ = ∫ i, action r s v i ∂FourStateProbability.μ :=
      integral_congr_ae (FourStateProbability.observable_ae _)
    _ = ∫ i, v i ∂FourStateProbability.μ := action_mean r s v
    _ = _ := (integral_congr_ae (FourStateProbability.observable_ae _)).symm

theorem L2operator_composition (r s u v : ℝ) :
    L2operator r s*L2operator u v=L2operator (r*u) (s*v) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨w,rfl⟩ := observable_surjective f
  change L2operator r s (L2operator u v (FourStateProbability.observable w))=_
  rw [L2operator_action,L2operator_action,L2operator_action,action_composition]
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
