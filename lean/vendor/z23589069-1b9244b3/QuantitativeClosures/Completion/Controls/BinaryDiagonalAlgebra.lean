import QuantitativeClosures.Completion.Controls.BinaryDiagonal
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.FourState QuantitativeClosures.Completion
set_option maxHeartbeats 1000000
theorem linear_comp (a b d u v w : ℝ) : (linear a b d).comp (linear u v w)=linear (a*u) (b*v) (d*w) := by
  apply LinearMap.ext
  intro f
  change synth ![0,a*coeff (synth ![0,u*coeff f 1,v*coeff f 2,w*coeff f 3]) 1,
    b*coeff (synth ![0,u*coeff f 1,v*coeff f 2,w*coeff f 3]) 2,
    d*coeff (synth ![0,u*coeff f 1,v*coeff f 2,w*coeff f 3]) 3]=_
  rw [coeff_synth]
  funext i
  simp [linear,synth]
  ring
theorem linear_sub (a b d u v w : ℝ) : linear a b d-linear u v w=linear (a-u) (b-v) (d-w) := by
  apply LinearMap.ext
  intro f
  funext i
  simp [linear,synth]
  ring
theorem centered_mul (a b d u v w : ℝ) : centered a b d*centered u v w=centered (a*u) (b*v) (d*w) := by
  unfold centered
  rw [←FourStateHilbert.restrict_comp]
  simp only [linear_comp]
theorem centered_sub (a b d u v w : ℝ) : centered a b d-centered u v w=centered (a-u) (b-v) (d-w) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change FourStateHilbert.coefficients (linear a b d (FourStateHilbert.synthesis f.val))-
    FourStateHilbert.coefficients (linear u v w (FourStateHilbert.synthesis f.val))=_
  rw [←FourStateHilbert.coefficients.map_sub]
  change FourStateHilbert.coefficients ((linear a b d-linear u v w) (FourStateHilbert.synthesis f.val))=_
  rw [linear_sub]
  rfl
theorem physical_mul (a b d u v w : ℝ) : physical a b d*physical u v w=physical (a*u) (b*v) (d*w) := by
  rw [physical,physical,←FourStateProbability.transport_mul,centered_mul]
  rfl
theorem physical_sub (a b d u v w : ℝ) : physical a b d-physical u v w=physical (a-u) (b-v) (d-w) := by
  rw [physical,physical,←FourStateProbability.transport_sub,centered_sub]
  rfl
theorem projection_linear : FourStateHilbert.projectionLinear=linear 1 0 0 := by
  apply LinearMap.ext
  intro f
  funext i
  simp [FourStateHilbert.projectionLinear,P,linear,synth]
theorem actual_lens : FourStateProbability.physicalP=physical 1 0 0 := by
  unfold FourStateProbability.physicalP physical centered
  congr 1
  unfold FourStateHilbert.centeredP
  simp only [projection_linear]
theorem actual_identity : physical 1 1 1=1 := by
  have h : centered 1 1 1=1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    change FourStateHilbert.coefficients (synth ![0,
      1*coeff (FourStateHilbert.synthesis f.val) 1,
      1*coeff (FourStateHilbert.synthesis f.val) 2,
      1*coeff (FourStateHilbert.synthesis f.val) 3])=f.val
    simp only [one_mul]
    rw [show coeff (FourStateHilbert.synthesis f.val)=WithLp.ofLp f.val from
      congrArg WithLp.ofLp (FourStateHilbert.coefficients_synthesis f.val)]
    ext i
    change coeff (synth ![0,f.val 1,f.val 2,f.val 3]) i=f.val i
    rw [coeff_synth]
    have hf : f.val 0=0 := (FourStateHilbert.mem_centered f.val).mp f.property
    fin_cases i <;> simp [hf]
  rw [physical,h,FourStateProbability.transport_one]
theorem actual_hidden : 1-FourStateProbability.physicalP=physical 0 1 1 := by
  rw [←actual_identity,actual_lens,physical_sub]
  norm_num
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
