import Mathlib
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open RCLike
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Positivity on the actual (possibly proper and unbounded) operator domain. -/
def Positive (L : H →ₗ.[𝕜] H) : Prop :=
  ∀ x : L.domain, 0 ≤ re (inner 𝕜 (x : H) (L x))

/-- Sum of the two coordinates of the actual closed operator graph. -/
def graphSum (L : H →ₗ.[𝕜] H) : L.graph →L[𝕜] H :=
  (ContinuousLinearMap.fst 𝕜 H H + ContinuousLinearMap.snd 𝕜 H H).comp L.graph.subtypeL

@[simp] theorem graphSum_apply (L : H →ₗ.[𝕜] H) (x : L.graph) :
    graphSum L x = x.val.1+x.val.2 := rfl

theorem positive_shift_bound (L : H →ₗ.[𝕜] H) (hp : Positive L) (x : L.domain) :
    ‖(x : H)‖ ≤ ‖(x : H)+L x‖ := by
  have hpos := hp x
  have hcs := re_inner_le_norm (𝕜 := 𝕜) (x : H) ((x : H)+L x)
  rw [inner_add_right,map_add,← norm_sq_eq_re_inner] at hcs
  by_cases hz : ‖(x : H)‖=0
  · rw [hz]; exact norm_nonneg _
  have hn : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  nlinarith

theorem graphSum_lower_bound (L : H →ₗ.[𝕜] H) (hp : Positive L) (x : L.graph) :
    ‖x‖ ≤ 2*‖graphSum L x‖ := by
  obtain ⟨v,hv1,hv2⟩ := L.mem_graph_iff.mp x.property
  have h1 : ‖x.val.1‖ ≤ ‖graphSum L x‖ := by
    rw [graphSum_apply,← hv1,← hv2]; exact positive_shift_bound L hp v
  have h2 : ‖x.val.2‖ ≤ 2*‖graphSum L x‖ := by
    have heq : x.val.2 = graphSum L x-x.val.1 := by simp
    have hh := norm_sub_le (graphSum L x) x.val.1
    rw [← heq] at hh; linarith
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ _
  exact max_le (by linarith [norm_nonneg (graphSum L x)]) h2

/-- The range is closed using completeness of the actual graph, not completeness
of the operator domain in its ambient norm. -/
theorem graphSum_closed_range (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    IsClosed (Set.range (graphSum L)) := by
  haveI : CompleteSpace L.graph := hL.isClosed.completeSpace_coe
  have ha : AntilipschitzWith 2 (graphSum L) :=
    (graphSum L).antilipschitz_of_bound (K := 2) (graphSum_lower_bound L hp)
  exact ha.isClosed_range (graphSum L).uniformContinuous

/-- Orthogonality to the shifted range earns actual adjoint-domain membership. -/
theorem graphSum_orthogonal_zero (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (y : H) (hy : ∀ x : L.graph, inner 𝕜 y (graphSum L x)=0) : y=0 := by
  have repr : ∀ x : L.domain, inner 𝕜 (-y) (x : H)=inner 𝕜 y (L x) := by
    intro x
    have hh := hy ⟨((x : H),L x), L.mem_graph_iff.mpr ⟨x,rfl,rfl⟩⟩
    simp only [graphSum_apply,inner_add_right] at hh
    rw [inner_neg_left]; linear_combination -hh
  have hyadj : y ∈ L.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨-y,repr⟩
  have hadj : ∃ hy : y ∈ L.adjoint.domain, L.adjoint ⟨y,hy⟩ = -y :=
    ⟨hyadj, LinearPMap.adjoint_apply_eq hL.dense_domain _ repr⟩
  have heq : L.adjoint=L := hL.star_eq
  rw [heq] at hadj
  obtain ⟨hyL,hval⟩ := hadj
  have hh := hp ⟨y,hyL⟩
  rw [hval,inner_neg_right,map_neg,← norm_sq_eq_re_inner] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])

/-- Surjectivity of I+L on the original operator graph. -/
theorem graphSum_surjective (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    Function.Surjective (graphSum L) := by
  have hc : IsClosed ((graphSum L).range : Set H) := graphSum_closed_range L hL hp
  haveI : CompleteSpace (graphSum L).range := hc.completeSpace_coe
  have ho : (graphSum L).rangeᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro y hy
    change y=0
    apply graphSum_orthogonal_zero L hL hp y
    intro x
    have hh := (Submodule.mem_orthogonal _ y).mp hy (graphSum L x)
      (LinearMap.mem_range.mpr ⟨x,rfl⟩)
    exact (inner_conj_symm _ _).symm.trans (by rw [hh]; simp)
  have ht : (graphSum L).range=⊤ := Submodule.orthogonal_eq_bot_iff.mp ho
  exact LinearMap.range_eq_top.mp ht

/-- The inverse of the shifted graph is earned from surjectivity and coercivity. -/
def graphEquiv (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) : L.graph ≃L[𝕜] H := by
  haveI : CompleteSpace L.graph := hL.isClosed.completeSpace_coe
  exact ContinuousLinearEquiv.ofBijective (graphSum L)
    (LinearMap.ker_eq_bot.mpr ((graphSum L).antilipschitz_of_bound (K := 2) (graphSum_lower_bound L hp)).injective)
    (LinearMap.range_eq_top.mpr (graphSum_surjective L hL hp))

/-- Actual bounded resolvent (I+L)^(-1), constructed from the original graph. -/
def resolvent (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) : H →L[𝕜] H :=
  (ContinuousLinearMap.fst 𝕜 H H).comp
    (L.graph.subtypeL.comp (graphEquiv L hL hp).symm.toContinuousLinearMap)

theorem resolvent_graph (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) :
    (resolvent L hL hp f, f-resolvent L hL hp f) ∈ L.graph := by
  let x := (graphEquiv L hL hp).symm f
  have hh := (graphEquiv L hL hp).apply_symm_apply f
  change x.val.1+x.val.2=f at hh
  have hf : resolvent L hL hp f=x.val.1 := rfl
  rw [hf]
  have h2 : f-x.val.1=x.val.2 := by rw [← hh]; abel
  rw [h2]; exact x.property

theorem resolvent_domain (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) :
    resolvent L hL hp f ∈ L.domain := by
  obtain ⟨x,hx,_⟩ := L.mem_graph_iff.mp (resolvent_graph L hL hp f)
  change (x : H)=resolvent L hL hp f at hx
  exact hx ▸ x.property

theorem resolvent_generator (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) :
    L ⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩ = f-resolvent L hL hp f := by
  obtain ⟨x,hx,hv⟩ := L.mem_graph_iff.mp (resolvent_graph L hL hp f)
  have hh : x=⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩ := Subtype.ext hx
  rw [← hh]; exact hv

theorem resolvent_shift (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) (x : L.domain) :
    resolvent L hL hp ((x : H)+L x) = x := by
  let g : L.graph := ⟨((x : H),L x), L.mem_graph_iff.mpr ⟨x,rfl,rfl⟩⟩
  have hh := (graphEquiv L hL hp).symm_apply_apply g
  exact congrArg (fun z : L.graph => z.val.1) hh

theorem resolvent_injective (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    Function.Injective (resolvent L hL hp) := by
  intro f g hfg
  have hf := resolvent_generator L hL hp f
  have hg := resolvent_generator L hL hp g
  have heq : (⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩ : L.domain) =
      ⟨resolvent L hL hp g,resolvent_domain L hL hp g⟩ := Subtype.ext hfg
  rw [heq,hg,hfg] at hf
  exact sub_left_injective hf.symm

theorem resolvent_range (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    (resolvent L hL hp).range = L.domain := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩; exact resolvent_domain L hL hp g
  · intro hf; exact ⟨f+L ⟨f,hf⟩,resolvent_shift L hL hp ⟨f,hf⟩⟩

theorem resolvent_dense_range (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    DenseRange (resolvent L hL hp) := by
  change Dense (Set.range (resolvent L hL hp))
  change Dense ((resolvent L hL hp).range : Set H)
  rw [resolvent_range]; exact hL.dense_domain

theorem resolvent_contraction (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    ‖resolvent L hL hp‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hh := positive_shift_bound L hp ⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩
  rw [resolvent_generator] at hh
  simpa using hh

theorem resolvent_inner (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) (f g : H) :
    inner 𝕜 (resolvent L hL hp f) g = inner 𝕜 f (resolvent L hL hp g) := by
  have heq : L.adjoint=L := hL.star_eq
  have hs := LinearPMap.adjoint_isFormalAdjoint hL.dense_domain
  rw [heq] at hs
  have hh := hs ⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩
    ⟨resolvent L hL hp g,resolvent_domain L hL hp g⟩
  rw [resolvent_generator,resolvent_generator,inner_sub_left,inner_sub_right] at hh
  exact sub_left_injective hh.symm

theorem resolvent_selfAdjoint (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    IsSelfAdjoint (resolvent L hL hp) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  ext f
  apply ext_inner_right 𝕜
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,← resolvent_inner]

theorem resolvent_positive (L : H →ₗ.[𝕜] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    (resolvent L hL hp).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨resolvent_selfAdjoint L hL hp,?_⟩
  intro f
  have hh := hp ⟨resolvent L hL hp f,resolvent_domain L hL hp f⟩
  rw [resolvent_generator,inner_sub_right,map_sub,← norm_sq_eq_re_inner] at hh
  have hs := resolvent_inner L hL hp f f
  change 0 ≤ re (inner 𝕜 (resolvent L hL hp f) f)
  change 0 ≤ re (inner 𝕜 (resolvent L hL hp f) f)-‖resolvent L hL hp f‖^2 at hh
  rw [hs] at hh ⊢
  nlinarith [sq_nonneg ‖resolvent L hL hp f‖]

end QuantitativeClosures.Completion.Unbounded
