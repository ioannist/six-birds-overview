import QuantitativeClosures.Completion.Unbounded.SharpIdempotence
import QuantitativeClosures.Completion.Unbounded.RealRootFactors
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Native ORIGINAL real operator norm, earned through the isometric pair extension. -/
theorem real_near_projection_sharp_idempotence (T P : H →L[ℝ] H) (hp : T.IsPositive) (hn : ‖T‖≤1)
    (hP : IsSelfAdjoint P) (hi : IsIdempotentElem P) (eta : ℝ) (he0 : 0≤eta) (he : eta<1/2)
    (hc : ‖T-P‖≤eta) : ‖T*T-T‖≤eta*(1-eta) := by
  have hic : IsIdempotentElem (extendOperator P) := by
    change extendOperatorRingHom P*extendOperatorRingHom P=extendOperatorRingHom P
    rw [← map_mul]; exact congrArg extendOperator hi
  have hcc : ‖extendOperator T-extendOperator P‖≤eta := by
    change ‖extendOperatorRingHom T-extendOperatorRingHom P‖≤eta
    rw [← map_sub]
    change ‖extendOperator (T-P)‖≤eta
    rwa [extendOperator_norm]
  have hh := near_projection_sharp_idempotence (extendOperator T) (extendOperator P)
    (extendOperator_positive T hp) (by rwa [extendOperator_norm]) (extendOperator_selfAdjoint P hP)
    hic eta he0 he hcc
  have heq : extendOperator (T*T-T)=extendOperator T*extendOperator T-extendOperator T := by
    change extendOperatorRingHom (T*T-T)=_
    rw [map_sub,map_mul]; rfl
  rw [← heq,extendOperator_norm] at hh
  exact hh
end QuantitativeClosures.Completion.Unbounded
