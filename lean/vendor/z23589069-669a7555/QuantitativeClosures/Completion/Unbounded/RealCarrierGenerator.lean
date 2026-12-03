import QuantitativeClosures.Completion.Unbounded.RealCarrierRestriction
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def realCarrierGenerator (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) : W →ₗ.[ℝ] W :=
  generatorOf (realCarrierResolvent U L hL hp hg W hW hU)
    (realCarrierResolvent_injective U L hL hp hg W hW hU)

theorem realCarrierGenerator_domain (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (f : W) :
    f ∈ (realCarrierGenerator U L hL hp hg W hW hU).domain ↔ (f:H) ∈ L.domain :=
  realCarrierResolvent_range U L hL hp hg W hW hU f

theorem realCarrierGenerator_value (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W)
    (f : (realCarrierGenerator U L hL hp hg W hW hU).domain) :
    ∃ hf : ((f:W):H) ∈ L.domain,
      (realCarrierGenerator U L hL hp hg W hW hU f:H)=L ⟨((f:W):H),hf⟩ := by
  let B := realCarrierResolvent U L hL hp hg W hW hU
  have hf := f.property
  change (f:W) ∈ B.range at hf
  obtain ⟨g,hgf⟩ := hf
  have hfv : f=⟨B g,LinearMap.mem_range.mpr ⟨g,rfl⟩⟩ := Subtype.ext hgf.symm
  subst f
  refine ⟨resolvent_domain L hL hp (g:H),?_⟩
  change (generatorOf B _ ⟨B g,_⟩:H)=_
  rw [generatorOf_apply]
  exact (resolvent_generator L hL hp (g:H)).symm

/-- Actual dense, positive self-adjoint ORIGINAL restricted graph, earned from U invariance. -/
theorem realCarrierGenerator_selfAdjoint_positive (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    IsSelfAdjoint (realCarrierGenerator U L hL hp hg W hW hU) ∧
      Positive (realCarrierGenerator U L hL hp hg W hW hU) ∧
      Dense ((realCarrierGenerator U L hL hp hg W hW hU).domain:Set W) := by
  letI : CompleteSpace W := hW.completeSpace_coe
  let B := realCarrierResolvent U L hL hp hg W hW hU
  have hi := realCarrierResolvent_injective U L hL hp hg W hW hU
  have hpos : B.IsPositive := realCarrierOperator_positive _ _ _ (resolvent_positive L hL hp)
  have hn : ‖B‖≤1 := (realCarrierOperator_norm _ _ _).trans (resolvent_contraction L hL hp)
  exact ⟨generatorOf_selfAdjoint B hi hpos.isSelfAdjoint,
    generatorOf_positive B hi hpos hn,generatorOf_dense B hi hpos.isSelfAdjoint⟩

/-- BOTH intrinsic generator directions for the genuinely restricted original dynamics. -/
theorem realCarrierSemigroup_generator (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    (realCarrierSemigroup U W hU).generatorGraph=
      realNegativeGeneratorGraph (realCarrierGenerator U L hL hp hg W hW hU) := by
  ext p
  let G := realCarrierGenerator U L hL hp hg W hW hU
  constructor
  · intro hd
    have hdH := continuous_subtype_val.continuousAt.tendsto.comp hd
    change Tendsto (fun t:ℝ => t⁻¹ • (U.operators (Real.toNNReal t) (p.1:H)-(p.1:H)))
      (𝓝[>] 0) (𝓝 (p.2:H)) at hdH
    have hm : ((p.1:H),(p.2:H)) ∈ U.generatorGraph := hdH
    rw [hg] at hm
    obtain ⟨hf,hv⟩ := hm
    have hfg : p.1 ∈ G.domain := (realCarrierGenerator_domain U L hL hp hg W hW hU p.1).mpr hf
    obtain ⟨_,hval⟩ := realCarrierGenerator_value U L hL hp hg W hW hU ⟨p.1,hfg⟩
    refine ⟨hfg,?_⟩
    apply Subtype.ext
    change (p.2:H)=-(G ⟨p.1,hfg⟩:H)
    rw [hval]
    exact hv
  · rintro ⟨hf,hv⟩
    obtain ⟨hfH,hval⟩ := realCarrierGenerator_value U L hL hp hg W hW hU ⟨p.1,hf⟩
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun t:ℝ => t⁻¹ • (U.operators (Real.toNNReal t) (p.1:H)-(p.1:H)))
      (𝓝[>] 0) (𝓝 (p.2:H))
    have hl : ((p.1:H),-L ⟨(p.1:H),hfH⟩) ∈ U.generatorGraph := by
      rw [hg]; exact ⟨hfH,rfl⟩
    have he : (p.2:H)= -L ⟨(p.1:H),hfH⟩ := by
      rw [hv]
      change -(G ⟨p.1,hf⟩:H)=_
      rw [hval]
    rwa [he]

end QuantitativeClosures.Completion.Unbounded
