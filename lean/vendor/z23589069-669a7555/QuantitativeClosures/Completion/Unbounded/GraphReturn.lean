import QuantitativeClosures.Completion.Unbounded.Resolvent
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open RCLike
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The genuinely partial generator graph associated to an injective bounded
resolvent: domain is its actual range, with no bounded-generator assumption. -/
def generatorOf (B : H →L[𝕜] H) (hi : Function.Injective B) : H →ₗ.[𝕜] H where
  domain := B.range
  toFun := (LinearEquiv.ofInjective B.toLinearMap hi).symm.toLinearMap-B.range.subtype

@[simp] theorem generatorOf_domain (B : H →L[𝕜] H) (hi : Function.Injective B) :
    (generatorOf B hi).domain = B.range := rfl

theorem generatorOf_apply (B : H →L[𝕜] H) (hi : Function.Injective B) (f : H) :
    generatorOf B hi ⟨B f, LinearMap.mem_range.mpr ⟨f,rfl⟩⟩ = f-B f := by
  have hh := (LinearEquiv.ofInjective B.toLinearMap hi).symm_apply_apply f
  exact congrArg (fun g : H => g-B f) hh

/-- Exact graph recovery of the original densely defined self-adjoint operator. -/
theorem generatorOf_resolvent (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    generatorOf (resolvent L hL hp) (resolvent_injective L hL hp) = L := by
  apply LinearPMap.ext (resolvent_range L hL hp)
  intro f hf hg
  obtain ⟨g,hg⟩ := hf
  subst f
  exact (generatorOf_apply (resolvent L hL hp) (resolvent_injective L hL hp) g).trans
    (resolvent_generator L hL hp g).symm

/-- Closedness is proved by the original graph coordinates, even when the range
is proper and nonclosed in H. -/
theorem generatorOf_closed (B : H →L[𝕜] H) (hi : Function.Injective B) :
    (generatorOf B hi).IsClosed := by
  have heq : ((generatorOf B hi).graph : Set (H × H)) =
      {p | B (p.1+p.2)=p.1} := by
    ext p
    change p ∈ (generatorOf B hi).graph ↔ B (p.1+p.2)=p.1
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨f,hf,hv⟩
      obtain ⟨g,hg⟩ := f.property
      have hg' : (g - B g) = generatorOf B hi f := by
        have hh := generatorOf_apply B hi g
        have hx : (⟨B g, LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ : (generatorOf B hi).domain) = f := Subtype.ext hg
        rw [hx] at hh; exact hh.symm
      change B (p.1+p.2)=p.1
      rw [← hf,← hv,← hg',← hg]
      simp
    · intro hp
      change B (p.1+p.2)=p.1 at hp
      refine ⟨⟨p.1,LinearMap.mem_range.mpr ⟨p.1+p.2,hp⟩⟩,rfl,?_⟩
      have hh := generatorOf_apply B hi (p.1+p.2)
      have hx : (⟨B (p.1+p.2), LinearMap.mem_range.mpr ⟨p.1+p.2,rfl⟩⟩ : (generatorOf B hi).domain) =
          ⟨p.1,LinearMap.mem_range.mpr ⟨p.1+p.2,hp⟩⟩ := Subtype.ext hp
      rw [hx,hp] at hh
      simpa using hh
  change IsClosed ((generatorOf B hi).graph : Set (H × H))
  rw [heq]
  exact isClosed_eq (B.continuous.comp (continuous_fst.add continuous_snd)) continuous_fst

theorem selfAdjoint_dense_range (B : H →L[𝕜] H) (hi : Function.Injective B) (hB : IsSelfAdjoint B) :
    Dense (B.range : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [B.orthogonal_range]
  have heq : B.adjoint=B := hB.star_eq
  rw [heq]
  exact LinearMap.ker_eq_bot.mpr hi

theorem generatorOf_dense (B : H →L[𝕜] H) (hi : Function.Injective B) (hB : IsSelfAdjoint B) :
    Dense ((generatorOf B hi).domain : Set H) := selfAdjoint_dense_range B hi hB

/-- Symmetry of the genuine partial generator follows from the bounded adjoint. -/
theorem generatorOf_symmetric (B : H →L[𝕜] H) (hi : Function.Injective B) (hB : IsSelfAdjoint B) :
    (generatorOf B hi).IsFormalAdjoint (generatorOf B hi) := by
  intro x y
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  have hx : x=⟨B u,LinearMap.mem_range.mpr ⟨u,rfl⟩⟩ := Subtype.ext hu.symm
  have hy : y=⟨B v,LinearMap.mem_range.mpr ⟨v,rfl⟩⟩ := Subtype.ext hv.symm
  subst x; subst y
  simp only [generatorOf_apply,inner_sub_left,inner_sub_right]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  exact congrArg (fun a : 𝕜 => a-inner 𝕜 (B u) (B v)) (hs u v).symm

/-- Actual adjoint-domain equality; surjectivity is used through the range formula. -/
theorem generatorOf_selfAdjoint (B : H →L[𝕜] H) (hi : Function.Injective B) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (generatorOf B hi) := by
  let L := generatorOf B hi
  have hd : Dense (L.domain : Set H) := generatorOf_dense B hi hB
  have hsym := generatorOf_symmetric B hi hB
  have hsub : L ≤ L.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hsym
  have hdom : L.adjoint.domain ≤ L.domain := by
    intro y hy
    let w := L.adjoint ⟨y,hy⟩
    have hid : B w = y-B y := by
      apply ext_inner_right 𝕜
      intro v
      have hh := LinearPMap.adjoint_isFormalAdjoint hd ⟨y,hy⟩
        ⟨B v,LinearMap.mem_range.mpr ⟨v,rfl⟩⟩
      change inner 𝕜 w (B v)=inner 𝕜 y (generatorOf B hi ⟨B v,_⟩) at hh
      rw [generatorOf_apply,inner_sub_right] at hh
      have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
      calc
        _ = inner 𝕜 w (B v) := hs w v
        _ = inner 𝕜 y v-inner 𝕜 y (B v) := hh
        _ = inner 𝕜 y v-inner 𝕜 (B y) v := congrArg (fun a : 𝕜 => inner 𝕜 y v-a) (hs y v).symm
        _ = _ := (inner_sub_left _ _ _).symm
    change y ∈ B.range
    refine LinearMap.mem_range.mpr ⟨w+y,?_⟩
    calc
      _ = B w+B y := B.map_add w y
      _ = _ := by rw [hid]; abel
  have heq : L.adjoint=L := by
    apply LinearPMap.ext (le_antisymm hdom hsub.1)
    intro y hyLadj hyL
    exact (hsub.2 rfl).symm
  exact heq

theorem positive_contraction_square (B : H →L[𝕜] H) (hp : B.IsPositive) (hn : ‖B‖≤1) (f : H) :
    ‖B f‖^2 ≤ re (inner 𝕜 f (B f)) := by
  have hq := hp.re_inner_nonneg_right (f-B f)
  rw [B.map_sub,inner_sub_left,inner_sub_right,inner_sub_right,map_sub,map_sub,map_sub] at hq
  have hs : inner 𝕜 f (B (B f))=inner 𝕜 (B f) (B f) :=
    (hp.inner_left_eq_inner_right f (B f)).symm
  rw [hs,← norm_sq_eq_re_inner] at hq
  have hb : ‖B (B f)‖≤‖B f‖ := (B.le_opNorm _).trans (by nlinarith [norm_nonneg (B f)])
  have hc := re_inner_le_norm (𝕜:=𝕜) (B f) (B (B f))
  have hh : re (inner 𝕜 (B f) (B (B f))) ≤ ‖B f‖^2 := by
    nlinarith [norm_nonneg (B f)]
  linarith

/-- Positivity of the recovered unbounded generator is earned from the actual
positive contraction, without invoking a finite spectral model. -/
theorem generatorOf_positive (B : H →L[𝕜] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖≤1) : Positive (generatorOf B hi) := by
  intro x
  obtain ⟨f,hf⟩ := x.property
  have hx : x=⟨B f,LinearMap.mem_range.mpr ⟨f,rfl⟩⟩ := Subtype.ext hf.symm
  subst x
  rw [generatorOf_apply,inner_sub_right,map_sub,← norm_sq_eq_re_inner]
  have hs := inner_re_symm (𝕜:=𝕜) (B f) f
  have hh := positive_contraction_square B hp hn f
  linarith

/-- The inverse return is equality of the earned bounded operators. -/
theorem resolvent_generatorOf (B : H →L[𝕜] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖≤1) :
    resolvent (generatorOf B hi) (generatorOf_selfAdjoint B hi hp.isSelfAdjoint)
      (generatorOf_positive B hi hp hn)=B := by
  ext f
  have hh := resolvent_shift (generatorOf B hi) (generatorOf_selfAdjoint B hi hp.isSelfAdjoint)
    (generatorOf_positive B hi hp hn) ⟨B f,LinearMap.mem_range.mpr ⟨f,rfl⟩⟩
  rw [generatorOf_apply,add_sub_cancel] at hh
  exact hh

end QuantitativeClosures.Completion.Unbounded
