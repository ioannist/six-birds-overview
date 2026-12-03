import QuantitativeClosures.Completion.Unbounded.RootGraph
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def boundedRoot (B : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt B
def boundedComplementRoot (B : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1-B)

theorem boundedRoot_square (B : H →L[ℂ] H) (hp : B.IsPositive) : boundedRoot B*boundedRoot B=B :=
  CFC.sqrt_mul_sqrt_self B ((ContinuousLinearMap.nonneg_iff_isPositive B).mpr hp)

theorem boundedComplementRoot_square (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    boundedComplementRoot B*boundedComplementRoot B=1-B := by
  have hb : B≤1 := (CStarAlgebra.norm_le_one_iff_of_nonneg B
    ((ContinuousLinearMap.nonneg_iff_isPositive B).mpr hp)).mp hn
  exact CFC.sqrt_mul_sqrt_self (1-B) (sub_nonneg.mpr hb)

theorem boundedRoots_commute (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    Commute (boundedRoot B) (boundedComplementRoot B) := by
  have hb : 0≤B := (ContinuousLinearMap.nonneg_iff_isPositive B).mpr hp
  have hc : 0≤1-B := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg B hb).mp hn)
  have hcomm : Commute B (1-B) := (Commute.one_right B).sub_right (Commute.refl B)
  change Commute (CFC.sqrt B) (CFC.sqrt (1-B))
  rw [CFC.sqrt_eq_real_sqrt B hb,CFC.sqrt_eq_real_sqrt (1-B) hc]
  exact (hcomm.cfcₙ_real Real.sqrt).symm.cfcₙ_real Real.sqrt |>.symm

theorem boundedRoot_injective (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive) :
    Function.Injective (boundedRoot B) := by
  intro f g hh
  apply hi
  have heq := congrArg (fun T : H →L[ℂ] H => T f) (boundedRoot_square B hp)
  have heq' := congrArg (fun T : H →L[ℂ] H => T g) (boundedRoot_square B hp)
  change boundedRoot B (boundedRoot B f)=B f at heq
  change boundedRoot B (boundedRoot B g)=B g at heq'
  rw [← heq,← heq',hh]

def canonicalRoot (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive) : H →ₗ.[ℂ] H :=
  rootGraph (boundedRoot B) (boundedComplementRoot B) (boundedRoot_injective B hi hp)

theorem canonicalRoot_positive (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) : Positive (canonicalRoot B hi hp) := by
  have hk := CFC.sqrt_nonneg B
  have hc := CFC.sqrt_nonneg (1-B)
  exact rootGraph_positive _ _ _ (.of_nonneg hk)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
      (Commute.mul_nonneg hk hc (boundedRoots_commute B hp hn)))

theorem canonicalRoot_selfAdjoint (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) : IsSelfAdjoint (canonicalRoot B hi hp) := by
  have hk := CFC.sqrt_nonneg B
  have hc := CFC.sqrt_nonneg (1-B)
  have hcomm := boundedRoots_commute B hp hn
  have hsq : boundedRoot B*boundedRoot B+boundedComplementRoot B*boundedComplementRoot B=1 := by
    rw [boundedRoot_square B hp,boundedComplementRoot_square B hp hn]
    abel
  exact rootGraph_selfAdjoint _ _ _ (.of_nonneg hk) (.of_nonneg hc) hcomm hsq
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (Commute.mul_nonneg hk hc hcomm))

theorem canonicalRoot_closed (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) : (canonicalRoot B hi hp).IsClosed := (canonicalRoot_selfAdjoint B hi hp hn).isClosed

theorem boundedRoots_square_sum (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) :
    boundedRoot B*boundedRoot B+boundedComplementRoot B*boundedComplementRoot B=1 := by
  rw [boundedRoot_square B hp,boundedComplementRoot_square B hp hn]
  abel

/-- The root's square has exactly the original generator's domain. -/
theorem canonicalRoot_square_domain (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) (f : H) :
    f ∈ (generatorOf B hi).domain ↔ ∃ hf : f ∈ (canonicalRoot B hi hp).domain,
      canonicalRoot B hi hp ⟨f,hf⟩ ∈ (canonicalRoot B hi hp).domain := by
  have hh := rootGraph_square_domain (boundedRoot B) (boundedComplementRoot B)
    (boundedRoot_injective B hi hp) (boundedRoots_commute B hp hn) (boundedRoots_square_sum B hp hn) f
  rw [boundedRoot_square B hp] at hh
  exact hh

theorem canonicalRoot_square_apply (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) (g : H) :
    ∃ hf : B g ∈ (canonicalRoot B hi hp).domain,
      ∃ ha : canonicalRoot B hi hp ⟨B g,hf⟩ ∈ (canonicalRoot B hi hp).domain,
        canonicalRoot B hi hp ⟨canonicalRoot B hi hp ⟨B g,hf⟩,ha⟩=
          generatorOf B hi ⟨B g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := by
  have hh := rootGraph_square_apply (boundedRoot B) (boundedComplementRoot B)
    (boundedRoot_injective B hi hp) (boundedRoots_commute B hp hn) (boundedRoots_square_sum B hp hn) g
  have heq := congrArg (fun T : H →L[ℂ] H => T g) (boundedRoot_square B hp)
  change boundedRoot B (boundedRoot B g)=B g at heq
  rw [heq] at hh
  rw [generatorOf_apply]
  exact hh

/-- The complete form-coordinate space is the original Hilbert H; its actual
inclusion has precisely the partial root domain as its range. -/
theorem canonical_form_norm (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖≤1) (g : H) :
    ‖boundedRoot B g‖^2+‖boundedComplementRoot B g‖^2=‖g‖^2 :=
  rootGraph_norm_identity _ _ (.of_nonneg (CFC.sqrt_nonneg B))
    (.of_nonneg (CFC.sqrt_nonneg (1-B))) (boundedRoots_square_sum B hp hn) g

theorem canonical_form_core (B : H →L[ℂ] H) (hi : Function.Injective B) (hp : B.IsPositive)
    (hn : ‖B‖≤1) : Dense {g : H | boundedRoot B g ∈ (generatorOf B hi).domain} := by
  have hd := selfAdjoint_dense_range (boundedRoot B) (boundedRoot_injective B hi hp)
    (.of_nonneg (CFC.sqrt_nonneg B))
  have heq : {g : H | boundedRoot B g ∈ (generatorOf B hi).domain}=
      ((boundedRoot B).range : Set H) := by
    ext g
    constructor
    · rintro ⟨h,hh⟩
      have he := congrArg (fun T : H →L[ℂ] H => T h) (boundedRoot_square B hp)
      change boundedRoot B (boundedRoot B h)=B h at he
      exact ⟨h,(boundedRoot_injective B hi hp) (he.trans hh)⟩
    · rintro ⟨h,rfl⟩
      refine ⟨h,?_⟩
      exact (congrArg (fun T : H →L[ℂ] H => T h) (boundedRoot_square B hp)).symm
  rwa [heq]

def positiveSquareRoot (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L) : H →ₗ.[ℂ] H :=
  canonicalRoot (resolvent L hL hp) (resolvent_injective L hL hp) (resolvent_positive L hL hp)

theorem positiveSquareRoot_selfAdjoint (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    IsSelfAdjoint (positiveSquareRoot L hL hp) :=
  canonicalRoot_selfAdjoint _ _ _ (resolvent_contraction L hL hp)

theorem positiveSquareRoot_positive (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L) :
    Positive (positiveSquareRoot L hL hp) :=
  canonicalRoot_positive _ _ _ (resolvent_contraction L hL hp)

theorem positiveSquareRoot_square_domain (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (f : H) : f ∈ L.domain ↔ ∃ hf : f ∈ (positiveSquareRoot L hL hp).domain,
      positiveSquareRoot L hL hp ⟨f,hf⟩ ∈ (positiveSquareRoot L hL hp).domain := by
  have hh := canonicalRoot_square_domain (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f
  rw [generatorOf_resolvent] at hh
  exact hh

theorem positiveSquareRoot_square_apply (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (f : L.domain) : ∃ hf : (f : H) ∈ (positiveSquareRoot L hL hp).domain,
      ∃ ha : positiveSquareRoot L hL hp ⟨(f : H),hf⟩ ∈ (positiveSquareRoot L hL hp).domain,
        positiveSquareRoot L hL hp ⟨positiveSquareRoot L hL hp ⟨(f : H),hf⟩,ha⟩=L f := by
  have hh := canonicalRoot_square_apply (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) ((f : H)+L f)
  rw [generatorOf_apply] at hh
  have hg := resolvent_shift L hL hp f
  have hv : (f : H)+L f-resolvent L hL hp ((f : H)+L f)=L f := by rw [hg]; abel
  rw [hv] at hh
  simpa only [hg] using hh

end QuantitativeClosures.Completion.Unbounded
