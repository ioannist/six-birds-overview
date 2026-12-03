import QuantitativeClosuresPaper.Enlarged.FourState
import Mathlib.Data.Real.Sqrt
namespace QuantitativeClosuresPaper.Enlarged.FourState
noncomputable section
/-- The genuine norm for uniform probability measure on four states. -/
def L2norm (f : Vec) : ℝ := Real.sqrt (normSq f)
 theorem normSq_nonneg (f : Vec) : 0 ≤ normSq f := by
  rw [parseval]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
 theorem L2norm_squared (f : Vec) : (L2norm f)^2 = normSq f :=
  Real.sq_sqrt (normSq_nonneg f)
/-- ExactNorm implies a universal actual L² norm bound and a centered unit
attainer. This formally discharges the square-norm-to-norm readout bridge. -/
 theorem exactNorm_L2 {T : Op} {r : ℝ} (h : ExactNorm T r) :
    (∀ f,L2norm (T f) ≤ r*L2norm f) ∧
      ∃ f,coeff f 0=0 ∧ L2norm f=1 ∧ L2norm (T f)=r := by
  constructor
  · intro f
    have hs := Real.sqrt_le_sqrt (h.2.1 f)
    rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq h.1] at hs
    exact hs
  · obtain ⟨f,hc,hu,he⟩ := h.2.2
    refine ⟨f,hc,?_,?_⟩
    · simp [L2norm,hu]
    · simp [L2norm,he,Real.sqrt_sq h.1]
/-- Normalization differs from the ordinary Euclidean sum-of-squares by 1/4;
thus ordinary Euclidean lengths are twice uniform probability L² lengths. -/
 theorem euclidean_scaling (f : Vec) : Real.sqrt (∑ i,(f i)^2) = 2*L2norm f := by
  have he : (∑ i,(f i)^2) = 4*normSq f := by simp [normSq,inner,pow_two]; ring
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num [L2norm]
end
end QuantitativeClosuresPaper.Enlarged.FourState
