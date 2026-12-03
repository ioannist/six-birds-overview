import QuantitativeClosures.Completion.Unbounded.BinarySharpClosure
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.FourState QuantitativeClosures.Completion
set_option maxHeartbeats 1000000
def linear (a b d : ℝ) : Vec→ₗ[ℝ]Vec where
  toFun f:=synth ![0,a*coeff f 1,b*coeff f 2,d*coeff f 3]
  map_add' f g:=by funext i;simp [synth,coeff,FourState.inner,Fin.sum_univ_succ];ring
  map_smul' c f:=by funext i;simp [synth,coeff,FourState.inner,Fin.sum_univ_succ];ring
theorem preserves (a b d : ℝ) : FourStateHilbert.PreservesCenter (linear a b d) := by
  intro f hf
  change coeff (synth ![0,a*coeff f 1,b*coeff f 2,d*coeff f 3]) 0=0
  rw [coeff_synth]
  rfl
theorem exactNorm (a b d M : ℝ) (hM : 0≤M) (ha : |a|≤M) (hb : |b|≤M) (hd : |d|≤M)
    (he : |a|=M ∨ |b|=M ∨ |d|=M) : ExactNorm (linear a b d) M := by
  have hsa : a^2≤M^2 := by nlinarith [sq_abs a,abs_nonneg a]
  have hsb : b^2≤M^2 := by nlinarith [sq_abs b,abs_nonneg b]
  have hsd : d^2≤M^2 := by nlinarith [sq_abs d,abs_nonneg d]
  refine ⟨hM,?_,?_⟩
  · intro f
    change normSq (synth ![0,a*coeff f 1,b*coeff f 2,d*coeff f 3])≤_
    rw [normSq_synth,parseval]
    simp [Fin.sum_univ_succ,mul_pow]
    have h1:=mul_le_mul_of_nonneg_right hsa (sq_nonneg (coeff f 1))
    have h2:=mul_le_mul_of_nonneg_right hsb (sq_nonneg (coeff f 2))
    have h3:=mul_le_mul_of_nonneg_right hsd (sq_nonneg (coeff f 3))
    have h0:=mul_nonneg (sq_nonneg M) (sq_nonneg (coeff f 0))
    nlinarith
  · rcases he with he|he|he
    · refine ⟨x,?_,x_unit,?_⟩
      · norm_num [coeff,FourState.inner,one,x,Fin.sum_univ_succ]
      · change normSq (synth ![0,a*coeff x 1,b*coeff x 2,d*coeff x 3])=_
        rw [normSq_synth]
        norm_num [coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
        nlinarith [sq_abs a]
    · refine ⟨y,?_,y_unit,?_⟩
      · norm_num [coeff,FourState.inner,one,y,Fin.sum_univ_succ]
      · change normSq (synth ![0,a*coeff y 1,b*coeff y 2,d*coeff y 3])=_
        rw [normSq_synth]
        norm_num [coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
        nlinarith [sq_abs b]
    · refine ⟨z,?_,z_unit,?_⟩
      · norm_num [coeff,FourState.inner,one,z,Fin.sum_univ_succ]
      · change normSq (synth ![0,a*coeff z 1,b*coeff z 2,d*coeff z 3])=_
        rw [normSq_synth]
        norm_num [coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
        nlinarith [sq_abs d]
def centered (a b d : ℝ) := FourStateHilbert.restrict (linear a b d) (preserves a b d)
def physical (a b d : ℝ) := FourStateProbability.transport (centered a b d)
theorem physical_norm (a b d M : ℝ) (hM : 0≤M) (ha : |a|≤M) (hb : |b|≤M) (hd : |d|≤M)
    (he : |a|=M ∨ |b|=M ∨ |d|=M) : ‖physical a b d‖=M := by
  rw [physical,FourStateProbability.transport_norm]
  exact FourStateHilbert.restrict_norm (preserves a b d) (exactNorm a b d M hM ha hb hd he)
theorem centeredLinear_eq (r s : ℝ) : Unbounded.BinaryProduct.centeredLinear r s=linear r s (r*s) := by
  apply LinearMap.ext
  intro f
  exact Unbounded.BinaryProduct.centeredLinear_formula r s f
theorem original_operator (r s : ℝ) : Unbounded.BinaryProduct.physicalOperator r s=physical r s (r*s) := by
  change FourStateProbability.transport (Unbounded.BinaryProduct.centeredOperator r s)=
    FourStateProbability.transport (centered r s (r*s))
  apply congrArg FourStateProbability.transport
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change FourStateHilbert.coefficients (Unbounded.BinaryProduct.centeredLinear r s
    (FourStateHilbert.synthesis f.val))=FourStateHilbert.coefficients
    (linear r s (r*s) (FourStateHilbert.synthesis f.val))
  rw [centeredLinear_eq]
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
