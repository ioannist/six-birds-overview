import QuantitativeClosures.Completion.Unbounded.GraphReturn
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open RCLike
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Unbounded square-root graph, on the actual range of the bounded root K. -/
def rootGraph (K C : H →L[𝕜] H) (hi : Function.Injective K) : H →ₗ.[𝕜] H where
  domain := K.range
  toFun := C.toLinearMap.comp (LinearEquiv.ofInjective K.toLinearMap hi).symm.toLinearMap

theorem rootGraph_apply (K C : H →L[𝕜] H) (hi : Function.Injective K) (g : H) :
    rootGraph K C hi ⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩=C g :=
  congrArg C ((LinearEquiv.ofInjective K.toLinearMap hi).symm_apply_apply g)

theorem rootGraph_dense (K C : H →L[𝕜] H) (hi : Function.Injective K) (hK : IsSelfAdjoint K) :
    Dense ((rootGraph K C hi).domain : Set H) := selfAdjoint_dense_range K hi hK

theorem rootGraph_norm_identity (K C : H →L[𝕜] H) (hK : IsSelfAdjoint K) (hC : IsSelfAdjoint C)
    (hsq : K*K+C*C=1) (g : H) : ‖K g‖^2+‖C g‖^2=‖g‖^2 := by
  have hk : K.adjoint=K := hK.star_eq
  have hc : C.adjoint=C := hC.star_eq
  have hnK := K.apply_norm_sq_eq_inner_adjoint_right g
  have hnC := C.apply_norm_sq_eq_inner_adjoint_right g
  rw [hk] at hnK
  rw [hc] at hnC
  have heq := congrArg (fun T : H →L[𝕜] H => T g) hsq
  change K (K g)+C (C g)=g at heq
  rw [hnK,hnC,← map_add,← inner_add_right]
  change re (inner 𝕜 g (K (K g)+C (C g)))=‖g‖^2
  rw [heq,norm_sq_eq_re_inner (𝕜:=𝕜)]

theorem rootGraph_graph_range (K C : H →L[𝕜] H) (hi : Function.Injective K) :
    ((rootGraph K C hi).graph : Set (H×H))=Set.range (K.prod C) := by
  ext p
  change p ∈ (rootGraph K C hi).graph ↔ _
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨g,hg⟩ := x.property
    have hx' : x=⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hg.symm
    rw [hx',rootGraph_apply] at hv
    exact ⟨g,Prod.ext (hg.trans hx) hv⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩,rfl,rootGraph_apply K C hi g⟩

theorem rootGraph_closed (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hK : IsSelfAdjoint K) (hC : IsSelfAdjoint C) (hsq : K*K+C*C=1) :
    (rootGraph K C hi).IsClosed := by
  have hb : ∀ g, ‖g‖≤2*‖K.prod C g‖ := by
    intro g
    have hh := rootGraph_norm_identity K C hK hC hsq g
    have hk : ‖K g‖ ≤ max ‖K g‖ ‖C g‖ := le_max_left _ _
    have hc : ‖C g‖ ≤ max ‖K g‖ ‖C g‖ := le_max_right _ _
    change ‖g‖≤2 * max ‖K g‖ ‖C g‖
    nlinarith [norm_nonneg g,norm_nonneg (K g),norm_nonneg (C g)]
  change IsClosed ((rootGraph K C hi).graph : Set (H×H))
  rw [rootGraph_graph_range]
  exact ((K.prod C).antilipschitz_of_bound (K:=2) hb).isClosed_range (K.prod C).uniformContinuous

theorem rootGraph_symmetric (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hK : IsSelfAdjoint K) (hC : IsSelfAdjoint C) (hcomm : Commute K C) :
    (rootGraph K C hi).IsFormalAdjoint (rootGraph K C hi) := by
  intro x y
  obtain ⟨g,hg⟩ := x.property
  obtain ⟨h,hh⟩ := y.property
  have hx : x=⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hg.symm
  have hy : y=⟨K h,LinearMap.mem_range.mpr ⟨h,rfl⟩⟩ := Subtype.ext hh.symm
  subst x; subst y
  rw [rootGraph_apply,rootGraph_apply]
  have hk := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK
  have hc := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hC
  have heq : C (K h)=K (C h) := congrArg (fun T : H →L[𝕜] H => T h) hcomm.eq.symm
  exact (hc g (K h)).trans (heq ▸ (hk g (C h)).symm)

theorem rootGraph_positive (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hK : IsSelfAdjoint K) (hp : (K*C).IsPositive) : Positive (rootGraph K C hi) := by
  intro x
  obtain ⟨g,hg⟩ := x.property
  have hx : x=⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hg.symm
  subst x
  rw [rootGraph_apply]
  have hk := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK
  change 0≤re (inner 𝕜 (K g) (C g))
  have heq : inner 𝕜 (K g) (C g)=inner 𝕜 g (K (C g)) := hk g (C g)
  rw [heq]
  exact hp.re_inner_nonneg_right g

/-- Symmetry plus surjectivity of the actual shifted domain operator gives
adjoint-domain equality. No boundedness of the partial operator is assumed. -/
theorem selfAdjoint_of_shift_surjective (L : H →ₗ.[𝕜] H) (hd : Dense (L.domain : Set H))
    (hs : L.IsFormalAdjoint L) (ho : Function.Surjective (fun x : L.domain => (x : H)+L x)) :
    IsSelfAdjoint L := by
  have hsub : L≤L.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hs
  have hdom : L.adjoint.domain≤L.domain := by
    intro y hy
    let w := L.adjoint ⟨y,hy⟩
    obtain ⟨x,hx⟩ := ho (y+w)
    have heq : y=(x : H) := by
      apply ext_inner_right 𝕜
      intro z
      obtain ⟨v,hv⟩ := ho z
      rw [← hv,inner_add_right,inner_add_right]
      have ha := LinearPMap.adjoint_isFormalAdjoint hd ⟨y,hy⟩ v
      change inner 𝕜 w (v : H)=inner 𝕜 y (L v) at ha
      rw [← ha,← inner_add_left,← hx,inner_add_left,hs x v]
    exact heq.symm ▸ x.property
  have heq : L.adjoint=L := by
    apply LinearPMap.ext (le_antisymm hdom hsub.1)
    intro y hyadj hyL
    exact (hsub.2 rfl).symm
  exact heq

theorem root_sum_surjective (K C : H →L[𝕜] H) (hK : IsSelfAdjoint K) (hC : IsSelfAdjoint C)
    (hsq : K*K+C*C=1) (hp : (K*C).IsPositive) : Function.Surjective (K+C) := by
  have hb : ∀ g, ‖g‖≤‖(K+C) g‖ := by
    intro g
    have hh := rootGraph_norm_identity K C hK hC hsq g
    have hk := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK
    have hpos : 0≤re (inner 𝕜 (K g) (C g)) := by
      have heq : inner 𝕜 (K g) (C g)=inner 𝕜 g (K (C g)) := hk g (C g)
      rw [heq]
      exact hp.re_inner_nonneg_right g
    have hn := norm_add_sq (𝕜:=𝕜) (K g) (C g)
    change ‖g‖≤‖K g+C g‖
    nlinarith [norm_nonneg g,norm_nonneg (K g+C g)]
  have ha := (K+C).antilipschitz_of_bound (K:=1) (by simpa using hb)
  have hc : IsClosed ((K+C).range : Set H) := ha.isClosed_range (K+C).uniformContinuous
  haveI : CompleteSpace (K+C).range := hc.completeSpace_coe
  have hd := selfAdjoint_dense_range (K+C) ha.injective (hK.add hC)
  have ht : Set.range (K+C)=Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  intro y
  have hy : y ∈ Set.range (K+C) := by rw [ht]; trivial
  exact hy

theorem rootGraph_selfAdjoint (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hK : IsSelfAdjoint K) (hC : IsSelfAdjoint C) (hcomm : Commute K C)
    (hsq : K*K+C*C=1) (hp : (K*C).IsPositive) : IsSelfAdjoint (rootGraph K C hi) := by
  apply selfAdjoint_of_shift_surjective _ (rootGraph_dense K C hi hK)
    (rootGraph_symmetric K C hi hK hC hcomm)
  intro f
  obtain ⟨g,hg⟩ := root_sum_surjective K C hK hC hsq hp f
  refine ⟨⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩,?_⟩
  change K g+rootGraph K C hi ⟨K g,_⟩=f
  rw [rootGraph_apply]
  exact hg

/-- Equality of the actual squared-graph domain with Ran K², including the
converse implication from membership of both successive partial applications. -/
theorem rootGraph_square_domain (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hcomm : Commute K C) (hsq : K*K+C*C=1) (f : H) :
    f ∈ (K*K).range ↔ ∃ hf : f ∈ (rootGraph K C hi).domain,
      rootGraph K C hi ⟨f,hf⟩ ∈ (rootGraph K C hi).domain := by
  have hcomm' (g : H) : C (K g)=K (C g) :=
    congrArg (fun T : H →L[𝕜] H => T g) hcomm.eq.symm
  constructor
  · rintro ⟨g,hg⟩
    have hg' : K (K g)=f := hg
    have hf : f ∈ K.range := ⟨K g,hg'⟩
    refine ⟨hf,?_⟩
    have hx : (⟨f,hf⟩ : (rootGraph K C hi).domain)=
        ⟨K (K g),LinearMap.mem_range.mpr ⟨K g,rfl⟩⟩ := Subtype.ext hg'.symm
    rw [hx,rootGraph_apply]
    exact ⟨C g,hcomm' g |>.symm⟩
  · rintro ⟨hf,ha⟩
    have hf0 := hf
    obtain ⟨g,hg⟩ := hf0
    have hx : (⟨f,hf⟩ : (rootGraph K C hi).domain)=
        ⟨K g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hg.symm
    rw [hx,rootGraph_apply] at ha
    obtain ⟨h,hh⟩ := ha
    have hh' : K h=C g := hh
    have heq := congrArg (fun T : H →L[𝕜] H => T g) hsq
    change K (K g)+C (C g)=g at heq
    have hg' : K (K g+C h)=g := by
      rw [K.map_add,← hcomm' h,hh']
      exact heq
    exact ⟨K g+C h,by change K (K (K g+C h))=f; rw [hg']; exact hg⟩

/-- Value identity on the actual squared domain. -/
theorem rootGraph_square_apply (K C : H →L[𝕜] H) (hi : Function.Injective K)
    (hcomm : Commute K C) (hsq : K*K+C*C=1) (g : H) :
    ∃ hf : K (K g) ∈ (rootGraph K C hi).domain,
      ∃ ha : rootGraph K C hi ⟨K (K g),hf⟩ ∈ (rootGraph K C hi).domain,
        rootGraph K C hi ⟨rootGraph K C hi ⟨K (K g),hf⟩,ha⟩=g-K (K g) := by
  have hcomm' : C (K g)=K (C g) :=
    congrArg (fun T : H →L[𝕜] H => T g) hcomm.eq.symm
  let hf : K (K g) ∈ (rootGraph K C hi).domain := ⟨K g,rfl⟩
  have hv : rootGraph K C hi ⟨K (K g),hf⟩=K (C g) :=
    (rootGraph_apply K C hi (K g)).trans hcomm'
  let ha : rootGraph K C hi ⟨K (K g),hf⟩ ∈ (rootGraph K C hi).domain := hv.symm ▸ ⟨C g,rfl⟩
  refine ⟨hf,ha,?_⟩
  have hx : (⟨rootGraph K C hi ⟨K (K g),hf⟩,ha⟩ : (rootGraph K C hi).domain)=
      ⟨K (C g),LinearMap.mem_range.mpr ⟨C g,rfl⟩⟩ := Subtype.ext hv
  rw [hx,rootGraph_apply]
  have heq := congrArg (fun T : H →L[𝕜] H => T g) hsq
  change K (K g)+C (C g)=g at heq
  exact eq_sub_of_add_eq' heq

end QuantitativeClosures.Completion.Unbounded
