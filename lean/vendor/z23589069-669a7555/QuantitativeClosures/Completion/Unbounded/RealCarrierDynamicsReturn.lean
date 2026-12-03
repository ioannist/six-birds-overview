import QuantitativeClosures.Completion.Unbounded.RealCarrierGenerator
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The norm/gap theorem for the ORIGINAL dynamics on a closed physical carrier.
Its dense self-adjoint graph, domain intersection and generator identification
are all derived above, not recognition inputs. -/
theorem realInvariant_original_norm_gap (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) [Nontrivial W] (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (t : ℝ≥0) :
    ‖(realCarrierSemigroup U W hU).operators t‖=
      Real.exp (-(t:ℝ)*sInf (originalRealGraphSpectrum (realCarrierGenerator U L hL hp hg W hW hU))) := by
  letI : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨hSA,hpG,_⟩ := realCarrierGenerator_selfAdjoint_positive U L hL hp hg W hW hU
  exact original_real_semigroup_norm_gap (realCarrierSemigroup U W hU) _ hSA hpG
    (realCarrierSemigroup_generator U L hL hp hg W hW hU) t

/-- Both directions of the actual restricted physical-time certificate. -/
theorem realInvariant_original_certificate (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) [Nontrivial W] (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (t : ℝ≥0) (ht : 0<(t:ℝ))
    (rho : ℝ) (hr : 0<rho) :
    ‖(realCarrierSemigroup U W hU).operators t‖≤rho ↔
      -Real.log rho/(t:ℝ)≤sInf (originalRealGraphSpectrum (realCarrierGenerator U L hL hp hg W hW hU)) := by
  letI : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨hSA,hpG,_⟩ := realCarrierGenerator_selfAdjoint_positive U L hL hp hg W hW hU
  exact original_real_certificate_iff (realCarrierSemigroup U W hU) _ hSA hpG
    (realCarrierSemigroup_generator U L hL hp hg W hW hU) t ht rho hr

theorem realInvariant_original_zero_carrier (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) [Subsingleton W] (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (t : ℝ≥0) :
    originalRealGraphSpectrum (realCarrierGenerator U L hL hp hg W hW hU)=∅ ∧
      (∀ f : W, (realCarrierSemigroup U W hU).operators t f=f) ∧
      ‖(realCarrierSemigroup U W hU).operators t‖=0 := by
  letI : CompleteSpace W := hW.completeSpace_coe
  refine ⟨original_real_zero_spectrum _,fun f => Subsingleton.elim _ _,?_⟩
  have he : (realCarrierSemigroup U W hU).operators t=0 := Subsingleton.elim _ _
  rw [he,norm_zero]

/-- An independently supplied monotone actual-target bridge on the restricted spectrum. -/
theorem realInvariant_original_target {Y : Type*} [Preorder Y]
    (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) [Nontrivial W] (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (t : ℝ≥0) (ht : 0<(t:ℝ))
    (rho : ℝ) (hr : 0<rho) (hc : ‖(realCarrierSemigroup U W hU).operators t‖≤rho)
    (readout : ℝ → Y) (hm : Monotone readout) (actual : Y)
    (bridge : readout (sInf (originalRealGraphSpectrum (realCarrierGenerator U L hL hp hg W hW hU)))≤actual) :
    readout (-Real.log rho/(t:ℝ))≤actual :=
  (hm ((realInvariant_original_certificate U L hL hp hg W hW hU t ht rho hr).mp hc)).trans bridge

end QuantitativeClosures.Completion.Unbounded
