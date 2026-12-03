import QuantitativeClosures.Completion.Unbounded.BinaryProductProbability
import QuantitativeClosures.Completion.Unbounded.RealSuppliedDynamics
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

def decay (a : ℝ) (t : ℝ≥0) : ℝ := Real.exp (-a*(t:ℝ))

theorem decay_add (a : ℝ) (s t : ℝ≥0) : decay a (s+t)=decay a s*decay a t := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem decay_unit_interval (a : ℝ) (ha : 0≤a) (t : ℝ≥0) : decay a t∈Set.Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  apply Real.exp_le_one_iff.mpr
  simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg ha t.property)

/-- Original all-time native probability L2 dynamics, independently of any N-budget. -/
def semigroup (a b : ℝ) : RealStrongSemigroup ((Fin 4) →₂[FourStateProbability.μ] ℝ) where
  operators t := L2operator (decay a t) (decay b t)
  at_zero := by
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨v,rfl⟩ := observable_surjective f
    rw [L2operator_action]
    simp only [decay,NNReal.coe_zero,mul_zero,neg_zero,Real.exp_zero]
    change FourStateProbability.observable (action 1 1 v)=FourStateProbability.observable v
    rw [walsh_action]
    simp only [one_mul]
    rw [show (![coeff v 0,coeff v 1,coeff v 2,coeff v 3]:Vec)=coeff v from by
      funext i; fin_cases i <;> rfl,reconstruct]
  add_time s t := by
    rw [decay_add,decay_add,L2operator_composition]
  strong_continuity f := by
    obtain ⟨v,rfl⟩ := observable_surjective f
    have hc : Continuous (fun t : ℝ≥0 =>
      WithLp.toLp 2 (![coeff v 0,decay a t*coeff v 1,decay b t*coeff v 2,
        decay a t*decay b t*coeff v 3]:Vec)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun _ : ℝ≥0 => coeff v 0)
        exact continuous_const
      · change Continuous (fun t : ℝ≥0 => decay a t*coeff v 1)
        unfold decay; fun_prop
      · change Continuous (fun t : ℝ≥0 => decay b t*coeff v 2)
        unfold decay; fun_prop
      · change Continuous (fun t : ℝ≥0 => decay a t*decay b t*coeff v 3)
        unfold decay; fun_prop
    have he : ∀ t : ℝ≥0, L2operator (decay a t) (decay b t) (FourStateProbability.observable v)=
      FourStateProbability.walshL2 (WithLp.toLp 2
        (![coeff v 0,decay a t*coeff v 1,decay b t*coeff v 2,decay a t*decay b t*coeff v 3]:Vec)) := by
      intro t
      rw [L2operator_action,walsh_action]
      rfl
    exact (FourStateProbability.walshL2.continuous.comp hc).congr (fun t => (he t).symm)

theorem semigroup_Markov (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (t : ℝ≥0) :
    IsSelfAdjoint ((semigroup a b).operators t) ∧
    (semigroup a b).operators t (FourStateProbability.observable one)=FourStateProbability.observable one ∧
    (∀ f : (Fin 4) →₂[FourStateProbability.μ] ℝ,
      (∀ᵐ i ∂FourStateProbability.μ,0≤f i) →
        ∀ᵐ i ∂FourStateProbability.μ,0≤(semigroup a b).operators t f i) ∧
    (∀ f : (Fin 4) →₂[FourStateProbability.μ] ℝ,
      ∫ i,(semigroup a b).operators t f i ∂FourStateProbability.μ=∫ i,f i ∂FourStateProbability.μ) :=
  ⟨L2operator_selfAdjoint _ _,L2operator_one _ _,
    L2operator_positive _ _ (decay_unit_interval a ha t) (decay_unit_interval b hb t),
    L2operator_invariant _ _⟩
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
