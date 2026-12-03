import QuantitativeClosures.Completion.Unbounded.Complexification
import QuantitativeClosures.Completion.Unbounded.GraphReturn
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The complexified domain contains exactly the pairs of original domain vectors. -/
def complexDomain (L : H →ₗ.[ℝ] H) : Submodule ℂ (ComplexHilbert H) where
  carrier := {v | realPart v ∈ L.domain ∧ imagPart v ∈ L.domain}
  zero_mem' := ⟨L.domain.zero_mem,L.domain.zero_mem⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨L.domain.add_mem hv.1 hw.1,L.domain.add_mem hv.2 hw.2⟩
  smul_mem' := by
    intro z v hv
    exact ⟨L.domain.sub_mem (L.domain.smul_mem z.re hv.1) (L.domain.smul_mem z.im hv.2),
      L.domain.add_mem (L.domain.smul_mem z.im hv.1) (L.domain.smul_mem z.re hv.2)⟩

/-- Coordinate extension of an actual partial operator; no domain enlargement. -/
def complexGraph (L : H →ₗ.[ℝ] H) : ComplexHilbert H →ₗ.[ℂ] ComplexHilbert H where
  domain := complexDomain L
  toFun := {
    toFun := fun v => WithLp.toLp 2 (L ⟨realPart v,v.property.1⟩,L ⟨imagPart v,v.property.2⟩)
    map_add' := by
      intro v w
      apply complexHilbert_ext <;>
        simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add]
      · exact L.map_add ⟨realPart v,v.property.1⟩ ⟨realPart w,w.property.1⟩
      · exact L.map_add ⟨imagPart v,v.property.2⟩ ⟨imagPart w,w.property.2⟩
    map_smul' := by
      intro z v
      apply complexHilbert_ext <;>
        simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_smul,imagPart_smul]
      · change L (z.re • (⟨realPart v,v.property.1⟩ : L.domain)-z.im • ⟨imagPart v,v.property.2⟩)=_
        rw [L.map_sub,L.map_smul,L.map_smul]
      · change L (z.im • (⟨realPart v,v.property.1⟩ : L.domain)+z.re • ⟨imagPart v,v.property.2⟩)=_
        rw [L.map_add,L.map_smul,L.map_smul] }

@[simp] theorem complexGraph_domain (L : H →ₗ.[ℝ] H) : (complexGraph L).domain=complexDomain L := rfl
@[simp] theorem complexGraph_real (L : H →ₗ.[ℝ] H) (v : (complexGraph L).domain) :
    realPart (complexGraph L v)=L ⟨realPart v,v.property.1⟩ := rfl
@[simp] theorem complexGraph_imag (L : H →ₗ.[ℝ] H) (v : (complexGraph L).domain) :
    imagPart (complexGraph L v)=L ⟨imagPart v,v.property.2⟩ := rfl

theorem complexGraph_dense (L : H →ₗ.[ℝ] H) (hd : Dense (L.domain : Set H)) :
    Dense ((complexGraph L).domain : Set (ComplexHilbert H)) := by
  have hh : DenseRange (fun x : L.domain => (x : H)) := by
    simpa only [DenseRange,Subtype.range_coe_subtype] using hd
  have hp := hh.prodMap hh
  have ht := (WithLp.toLp_surjective (2 : ENNReal)).denseRange.comp hp
    (WithLp.prod_continuous_toLp 2 H H)
  have heq : Set.range (WithLp.toLp 2 ∘ Prod.map (fun x : L.domain => (x : H))
      (fun x : L.domain => (x : H))) = ((complexGraph L).domain : Set (ComplexHilbert H)) := by
    ext v
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩; exact ⟨x.property,y.property⟩
    · intro hv
      exact ⟨(⟨realPart v,hv.1⟩,⟨imagPart v,hv.2⟩),rfl⟩
  change Dense (Set.range _) at ht
  rwa [heq] at ht

theorem complexGraph_formalAdjoint (L : H →ₗ.[ℝ] H) (hd : Dense (L.domain : Set H)) :
    (complexGraph L.adjoint).IsFormalAdjoint (complexGraph L) := by
  intro y x
  have hh := LinearPMap.adjoint_isFormalAdjoint hd
  change complexInner (complexGraph L.adjoint y) x=complexInner y (complexGraph L x)
  apply Complex.ext <;>
    simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,complexInner,complexGraph_real,complexGraph_imag]
  · exact congrArg₂ (·+·) (hh ⟨realPart y,y.property.1⟩ ⟨realPart x,x.property.1⟩)
      (hh ⟨imagPart y,y.property.2⟩ ⟨imagPart x,x.property.2⟩)
  · exact congrArg₂ (·-·) (hh ⟨realPart y,y.property.1⟩ ⟨imagPart x,x.property.2⟩)
      (hh ⟨imagPart y,y.property.2⟩ ⟨realPart x,x.property.1⟩)

/-- Actual adjoint-domain equality under complexification, including proper
unbounded domains. Both coordinate membership implications are proved. -/
theorem complexGraph_adjoint (L : H →ₗ.[ℝ] H) (hd : Dense (L.domain : Set H)) :
    (complexGraph L).adjoint=complexGraph L.adjoint := by
  have hdc := complexGraph_dense L hd
  have hsub : complexGraph L.adjoint ≤ (complexGraph L).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hdc (complexGraph_formalAdjoint L hd).symm
  have hdom : (complexGraph L).adjoint.domain ≤ (complexGraph L.adjoint).domain := by
    intro y hy
    let w := (complexGraph L).adjoint ⟨y,hy⟩
    have hh (x : L.domain) : complexInner w (realEmbed (x : H))=
        complexInner y (realEmbed (L x)) := by
      have ha := LinearPMap.adjoint_isFormalAdjoint hdc ⟨y,hy⟩
        ⟨realEmbed (x : H),⟨x.property,L.domain.zero_mem⟩⟩
      have hx : complexGraph L ⟨realEmbed (x : H),⟨x.property,L.domain.zero_mem⟩⟩ =
          realEmbed (L x) := by
        apply complexHilbert_ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realEmbed,complexGraph_real,complexGraph_imag]
        exact L.map_zero
      change inner ℂ w (realEmbed (x : H))=inner ℂ y _ at ha
      rw [hx] at ha
      exact ha
    have hr : realPart y ∈ L.adjoint.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨realPart w,?_⟩
      intro x
      have ha := congrArg Complex.re (hh x)
      simpa [complexInner,realEmbed] using ha
    have hi : imagPart y ∈ L.adjoint.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨imagPart w,?_⟩
      intro x
      have ha := congrArg Complex.im (hh x)
      simpa [complexInner,realEmbed] using ha
    exact ⟨hr,hi⟩
  apply LinearPMap.ext (le_antisymm hdom hsub.1)
  intro y hyc hyr
  exact (hsub.2 rfl).symm

theorem complexGraph_selfAdjoint (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) :
    IsSelfAdjoint (complexGraph L) := by
  change (complexGraph L).adjoint=complexGraph L
  rw [complexGraph_adjoint L hL.dense_domain]
  have heq : L.adjoint=L := hL.star_eq
  rw [heq]

theorem complexGraph_positive (L : H →ₗ.[ℝ] H) (hp : Positive L) :
    Positive (complexGraph L) := by
  intro v
  change 0 ≤ (complexInner v (complexGraph L v)).re
  change 0 ≤ inner ℝ (realPart v) (L ⟨realPart v,v.property.1⟩)+
    inner ℝ (imagPart v) (L ⟨imagPart v,v.property.2⟩)
  exact add_nonneg (hp ⟨realPart v,v.property.1⟩) (hp ⟨imagPart v,v.property.2⟩)

/-- Complexification preserves the earned resolvent itself, not just its norm. -/
theorem complexGraph_resolvent (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    resolvent (complexGraph L) (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)=
      extendOperator (resolvent L hL hp) := by
  let B := resolvent L hL hp
  ext v
  have hd : extendOperator B v ∈ (complexGraph L).domain :=
    ⟨resolvent_domain L hL hp (realPart v),resolvent_domain L hL hp (imagPart v)⟩
  have hv : complexGraph L ⟨extendOperator B v,hd⟩=v-extendOperator B v := by
    apply complexHilbert_ext
    · change L ⟨B (realPart v),_⟩=realPart v-B (realPart v)
      exact resolvent_generator L hL hp (realPart v)
    · change L ⟨B (imagPart v),_⟩=imagPart v-B (imagPart v)
      exact resolvent_generator L hL hp (imagPart v)
  have hh := resolvent_shift (complexGraph L) (complexGraph_selfAdjoint L hL)
    (complexGraph_positive L hp) ⟨extendOperator B v,hd⟩
  rw [hv,add_sub_cancel] at hh
  exact hh

theorem complexGraph_resolvent_norm (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    ‖resolvent (complexGraph L) (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)‖=
      ‖resolvent L hL hp‖ := by
  rw [complexGraph_resolvent,extendOperator_norm]

end QuantitativeClosures.Completion.Unbounded
