import QuantitativeClosures.Completion.Unbounded.BinaryCenteredNorm
import QuantitativeClosures.Completion.Unbounded.RealCarrierRestriction
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem centeredLinear_agrees (r s : ℝ) (f : Vec) (hf : coeff f 0=0) :
    centeredLinear r s f=action r s f := by
  rw [centeredLinear_formula,walsh_action,hf]

theorem L2operator_centered_intertwining (r s : ℝ) (a : FourStateHilbert.centered) :
    L2operator r s (FourStateProbability.centeredEmbedding a)=
      FourStateProbability.centeredEmbedding (centeredOperator r s a) := by
  rw [FourStateProbability.centeredEmbedding_apply,FourStateProbability.centeredEmbedding_apply,
    FourStateProbability.walshL2_apply,L2operator_action]
  change FourStateProbability.observable (action r s (FourStateHilbert.synthesis a.val))=
    FourStateProbability.walshL2 (FourStateHilbert.lift (centeredLinear r s) a.val)
  rw [FourStateHilbert.lift_apply,FourStateProbability.walshL2_apply,FourStateHilbert.synthesis_coefficients]
  rw [centeredLinear_agrees]
  change coeff (synth (WithLp.ofLp a.val)) 0=0
  rw [coeff_synth]
  exact a.property

/-- Exact ORIGINAL native physical restriction, rather than transported matrix metadata alone. -/
theorem physicalOperator_restriction (r s : ℝ) (f : FourStateProbability.physicalL2) :
    (physicalOperator r s f : (Fin 4) →₂[FourStateProbability.μ] ℝ)=L2operator r s f.val := by
  change FourStateProbability.centeredEmbedding (centeredOperator r s (FourStateProbability.centeredL2Equiv.symm f))=_
  rw [← L2operator_centered_intertwining]
  have he : FourStateProbability.centeredEmbedding (FourStateProbability.centeredL2Equiv.symm f)=f.val :=
    congrArg Subtype.val (FourStateProbability.centeredL2Equiv.apply_symm_apply f)
  rw [he]

theorem L2operator_physical_invariant (r s : ℝ) (f : (Fin 4) →₂[FourStateProbability.μ] ℝ)
    (hf : f∈FourStateProbability.physicalL2) : L2operator r s f∈FourStateProbability.physicalL2 := by
  have he := physicalOperator_restriction r s ⟨f,hf⟩
  exact he ▸ (physicalOperator r s ⟨f,hf⟩).property
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
