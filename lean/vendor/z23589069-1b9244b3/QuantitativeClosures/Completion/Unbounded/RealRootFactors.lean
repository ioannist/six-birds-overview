import QuantitativeClosures.Completion.Unbounded.RealOperatorRestriction
import QuantitativeClosures.Completion.Unbounded.RealRootUniqueness
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def extendOperatorRingHom : (H →L[ℝ] H) →+* (ComplexHilbert H →L[ℂ] ComplexHilbert H) where
  toFun := extendOperator
  map_zero' := by ext v; apply complexHilbert_ext <;> rfl
  map_one' := by ext v; apply complexHilbert_ext <;> rfl
  map_add' := by intro T S; ext v; apply complexHilbert_ext <;> rfl
  map_mul' := by intro T S; ext v; apply complexHilbert_ext <;> rfl

theorem extendOperator_faithful : Function.Injective (extendOperator (H:=H)) := by
  intro T S he
  ext x
  have hh := congrArg (fun R : ComplexHilbert H →L[ℂ] ComplexHilbert H => realPart (R (realEmbed x))) he
  exact hh

theorem realRestriction_selfAdjoint (T : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hT : IsSelfAdjoint T) (hc : ∀ v∈originalRealCarrier, T v∈originalRealCarrier) :
    IsSelfAdjoint (realRestrictOperator T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  apply extendOperator_faithful
  rw [extendOperator_adjoint,realRestrictOperator_extension T hc]
  exact hT.star_eq

theorem realRestriction_positive (T : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hT : T.IsPositive) (hc : ∀ v∈originalRealCarrier, T v∈originalRealCarrier) :
    (realRestrictOperator T).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨realRestriction_selfAdjoint T hT.isSelfAdjoint hc,?_⟩
  intro x
  have hh := hT.re_inner_nonneg_left (realEmbed x)
  rw [realRestrictOperator_embed T hc] at hh
  change 0≤(complexInner (realEmbed (realRestrictOperator T x)) (realEmbed x)).re at hh
  simpa [complexInner,realEmbed,ContinuousLinearMap.reApplyInnerSelf] using hh

theorem boundedRoot_real_carrier (T : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hp : T.IsPositive) (hc : ∀ v∈originalRealCarrier, T v∈originalRealCarrier) :
    ∀ v∈originalRealCarrier, boundedRoot T v∈originalRealCarrier := by
  intro v hv
  unfold boundedRoot
  rw [CFC.sqrt_eq_real_sqrt T ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hp),
    cfcₙ_eq_cfc (Real.continuous_sqrt.continuousOn),
    cfc_apply Real.sqrt T hp.isSelfAdjoint Real.continuous_sqrt.continuousOn]
  exact continuous_cfc_preserves_real_carrier T hp.isSelfAdjoint originalRealCarrier
    originalRealCarrier_closed hc _ v hv

def realBoundedRoot (B : H →L[ℝ] H) : H →L[ℝ] H := realRestrictOperator (boundedRoot (extendOperator B))
def realComplementRoot (B : H →L[ℝ] H) : H →L[ℝ] H := realRestrictOperator (boundedComplementRoot (extendOperator B))

theorem realBoundedRoot_carrier (B : H →L[ℝ] H) (hp : B.IsPositive) :
    ∀ v∈originalRealCarrier, boundedRoot (extendOperator B) v∈originalRealCarrier :=
  boundedRoot_real_carrier _ (extendOperator_positive B hp) (extendOperator_preserves_carrier B)

theorem realComplementRoot_carrier (B : H →L[ℝ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    ∀ v∈originalRealCarrier, boundedComplementRoot (extendOperator B) v∈originalRealCarrier := by
  have hpC : (1-extendOperator B).IsPositive := by
    apply ContinuousLinearMap.nonneg_iff_isPositive _ |>.mp
    apply sub_nonneg.mpr
    apply CStarAlgebra.norm_le_one_iff_of_nonneg _
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (extendOperator_positive B hp)) |>.mp
    rwa [extendOperator_norm]
  apply boundedRoot_real_carrier _ hpC
  intro v hv
  exact originalRealCarrier.sub_mem hv (extendOperator_preserves_carrier B v hv)

theorem realBoundedRoot_extension (B : H →L[ℝ] H) (hp : B.IsPositive) :
    extendOperator (realBoundedRoot B)=boundedRoot (extendOperator B) :=
  realRestrictOperator_extension _ (realBoundedRoot_carrier B hp)

theorem realComplementRoot_extension (B : H →L[ℝ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    extendOperator (realComplementRoot B)=boundedComplementRoot (extendOperator B) :=
  realRestrictOperator_extension _ (realComplementRoot_carrier B hp hn)

theorem realBoundedRoot_square (B : H →L[ℝ] H) (hp : B.IsPositive) :
    realBoundedRoot B*realBoundedRoot B=B := by
  apply extendOperator_faithful
  change extendOperatorRingHom (realBoundedRoot B*realBoundedRoot B)=extendOperator B
  rw [map_mul]
  change extendOperator (realBoundedRoot B)*extendOperator (realBoundedRoot B)=extendOperator B
  rw [realBoundedRoot_extension B hp]
  exact boundedRoot_square _ (extendOperator_positive B hp)

theorem realComplementRoot_square (B : H →L[ℝ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    realComplementRoot B*realComplementRoot B=1-B := by
  apply extendOperator_faithful
  change extendOperatorRingHom (realComplementRoot B*realComplementRoot B)=extendOperatorRingHom (1-B)
  rw [map_mul,map_sub,map_one]
  change extendOperator (realComplementRoot B)*extendOperator (realComplementRoot B)=1-extendOperator B
  rw [realComplementRoot_extension B hp hn]
  exact boundedComplementRoot_square _ (extendOperator_positive B hp) (by rwa [extendOperator_norm])

theorem realBoundedRoot_selfAdjoint (B : H →L[ℝ] H) (hp : B.IsPositive) : IsSelfAdjoint (realBoundedRoot B) :=
  realRestriction_selfAdjoint _ (.of_nonneg (CFC.sqrt_nonneg _)) (realBoundedRoot_carrier B hp)

theorem realComplementRoot_selfAdjoint (B : H →L[ℝ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    IsSelfAdjoint (realComplementRoot B) :=
  realRestriction_selfAdjoint _ (.of_nonneg (CFC.sqrt_nonneg _)) (realComplementRoot_carrier B hp hn)

theorem realRoots_commute (B : H →L[ℝ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    Commute (realBoundedRoot B) (realComplementRoot B) := by
  apply extendOperator_faithful
  change extendOperatorRingHom (realBoundedRoot B*realComplementRoot B)=
    extendOperatorRingHom (realComplementRoot B*realBoundedRoot B)
  rw [map_mul,map_mul]
  change extendOperator (realBoundedRoot B)*extendOperator (realComplementRoot B)=
    extendOperator (realComplementRoot B)*extendOperator (realBoundedRoot B)
  rw [realBoundedRoot_extension B hp,realComplementRoot_extension B hp hn]
  exact (boundedRoots_commute _ (extendOperator_positive B hp) (by rwa [extendOperator_norm])).eq

end QuantitativeClosures.Completion.Unbounded
