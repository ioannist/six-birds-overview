import QuantitativeClosures.Completion.Unbounded.CompetingRootResolvent
import QuantitativeClosures.Completion.Unbounded.RootNormalization
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniqueness against an ACTUAL positive self-adjoint competing partial graph,
with equality of BOTH squared-domain membership and squared action.
Neither boundedness nor a spectral profile of the competing root is an input. -/
theorem positiveSquareRoot_unique (L A : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hpL : Positive L)
    (hA : IsSelfAdjoint A) (hpA : Positive A)
    (hsq : squaredGraph A=(L.graph : Set (H × H))) :
    positiveSquareRoot L hL hpL=A := by
  let R := resolvent A hA hpA
  let B := resolvent L hL hpL
  let E := rootNormalizer R
  have hBD : B*rootDenominator R=R*R :=
    competing_resolvent_identity A L hA hpA hL hpL hsq
  obtain ⟨hK,hC⟩ := normalized_competing_roots R B
    (resolvent_positive A hA hpA) (resolvent_contraction A hA hpA) hBD
  have hdom : (positiveSquareRoot L hL hpL).domain=A.domain := by
    change (boundedRoot B).range=A.domain
    rw [hK]
    ext f
    constructor
    · rintro ⟨g,hg⟩
      have he : R (E g)=f := hg
      exact he ▸ resolvent_domain A hA hpA (E g)
    · intro hf
      obtain ⟨g,hg⟩ := (show f ∈ R.range from (resolvent_range A hA hpA).symm ▸ hf)
      obtain ⟨x,hx⟩ := rootNormalizer_surjective R (resolvent_selfAdjoint A hA hpA) g
      exact ⟨x,by change R (E x)=f; rw [hx]; exact hg⟩
  apply LinearPMap.ext hdom
  intro f hfRoot hfA
  have hf0 := hfRoot
  obtain ⟨g,hg⟩ := hf0
  have hr : R (E g)=f := by
    have hh := congrArg (fun T : H →L[ℂ] H => T g) hK
    exact hh.symm.trans hg
  have hxA : (⟨f,hfA⟩ : A.domain)=
      ⟨R (E g),resolvent_domain A hA hpA (E g)⟩ := Subtype.ext hr.symm
  have ha : A ⟨f,hfA⟩=boundedComplementRoot B g := by
    rw [hxA,resolvent_generator]
    have hh := congrArg (fun T : H →L[ℂ] H => T g) hC
    change boundedComplementRoot B g=E g-R (E g) at hh
    exact hh.symm
  have hxK : (⟨f,hfRoot⟩ : (positiveSquareRoot L hL hpL).domain)=
      ⟨boundedRoot B g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hg.symm
  rw [hxK]
  exact (rootGraph_apply _ _ _ g).trans ha.symm

end QuantitativeClosures.Completion.Unbounded
