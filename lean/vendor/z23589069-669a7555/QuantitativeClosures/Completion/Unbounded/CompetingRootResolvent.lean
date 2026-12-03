import QuantitativeClosures.Completion.Unbounded.RootCalculus
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The actual composed partial graph, including membership of both applications. -/
def squaredGraph (A : H →ₗ.[𝕜] H) : Set (H × H) :=
  {p | ∃ hf : p.1 ∈ A.domain, ∃ ha : A ⟨p.1,hf⟩ ∈ A.domain,
    A ⟨A ⟨p.1,hf⟩,ha⟩ = p.2}

/-- The squared domain of an arbitrary positive self-adjoint partial operator
is exactly the range of its squared shifted resolvent. -/
theorem competing_square_domain (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A)
    (hp : Positive A) (f : H) :
    f ∈ (resolvent A hA hp * resolvent A hA hp).range ↔
      ∃ hf : f ∈ A.domain, A ⟨f,hf⟩ ∈ A.domain := by
  let R := resolvent A hA hp
  constructor
  · rintro ⟨g,hg⟩
    change R (R g)=f at hg
    subst f
    refine ⟨resolvent_domain A hA hp (R g),?_⟩
    rw [resolvent_generator]
    exact A.domain.sub_mem (resolvent_domain A hA hp g)
      (resolvent_domain A hA hp (R g))
  · rintro ⟨hf,ha⟩
    let x : A.domain := ⟨f,hf⟩
    let y : A.domain := ⟨A x,ha⟩
    let z : A.domain := x+y
    refine ⟨(z : H)+A z,?_⟩
    change R (R ((z : H)+A z))=f
    rw [resolvent_shift]
    change R (f+A x)=f
    exact resolvent_shift A hA hp x

/-- Actual value of the competing root's square on Ran R². -/
theorem competing_square_value (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A)
    (hp : Positive A) (g : H) :
    (resolvent A hA hp (resolvent A hA hp g),
      ((1-resolvent A hA hp)*(1-resolvent A hA hp)) g) ∈ squaredGraph A := by
  let R := resolvent A hA hp
  let hf := resolvent_domain A hA hp (R g)
  have hv : A ⟨R (R g),hf⟩=R (g-R g) := by
    rw [resolvent_generator,R.map_sub]
  have ha : A ⟨R (R g),hf⟩ ∈ A.domain :=
    hv.symm ▸ resolvent_domain A hA hp (g-R g)
  refine ⟨hf,ha,?_⟩
  have hx : (⟨A ⟨R (R g),hf⟩,ha⟩ : A.domain)=
      ⟨R (g-R g),resolvent_domain A hA hp (g-R g)⟩ := Subtype.ext hv
  rw [hx,resolvent_generator]
  change g-R g-R (g-R g)=(1-R) ((1-R) g)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,R.map_sub]

/-- The shifted inverse formula is derived from equality of the ORIGINAL
squared graph, rather than supplied as a recognition premise. -/
theorem competing_resolvent_identity (A L : H →ₗ.[𝕜] H)
    (hA : IsSelfAdjoint A) (hpA : Positive A)
    (hL : IsSelfAdjoint L) (hpL : Positive L)
    (hsq : squaredGraph A = (L.graph : Set (H × H))) :
    resolvent L hL hpL *
      (resolvent A hA hpA * resolvent A hA hpA +
        (1-resolvent A hA hpA)*(1-resolvent A hA hpA)) =
      resolvent A hA hpA * resolvent A hA hpA := by
  ext g
  have hg := competing_square_value A hA hpA g
  rw [hsq] at hg
  obtain ⟨f,hf,hv⟩ := L.mem_graph_iff.mp hg
  have hh := resolvent_shift L hL hpL f
  rw [hf,hv] at hh
  exact hh

end QuantitativeClosures.Completion.Unbounded
