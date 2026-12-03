import QuantitativeClosures.Completion.Unbounded.RealBorelOperator
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex-linear bounded operators preserving a specified real carrier. -/
def realCarrierAlgebra (E : Submodule ℝ H) : Subalgebra ℝ (H →L[ℂ] H) where
  carrier := {T | ∀ f ∈ E, T f ∈ E}
  zero_mem' := by intro f hf; simpa using E.zero_mem
  one_mem' := by intro f hf; simpa using hf
  add_mem' := by intro T R hT hR f hf; exact E.add_mem (hT f hf) (hR f hf)
  mul_mem' := by intro T R hT hR f hf; exact hT (R f) (hR f hf)
  algebraMap_mem' := by
    intro r f hf
    change r • f ∈ E
    exact E.smul_mem r hf

theorem realCarrierAlgebra_closed (E : Submodule ℝ H) (hE : IsClosed (E : Set H)) :
    IsClosed (realCarrierAlgebra E : Set (H →L[ℂ] H)) := by
  change IsClosed {T : H →L[ℂ] H | ∀ f, f∈E → T f∈E}
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro hf
  exact hE.preimage ((by fun_prop : Continuous (fun T : H →L[ℂ] H => T f)))

/-- Real-polynomial density earns every real continuous CFC carrier return. -/
theorem continuous_cfc_preserves_real_carrier (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (E : Submodule ℝ H) (hE : IsClosed (E : Set H))
    (hBE : ∀ f ∈ E, B f∈E) (u : C(spectrum ℝ B,ℝ)) (f : H) (hf : f∈E) :
    (cfcHom hB) u f∈E := by
  let C : Subalgebra ℝ C(spectrum ℝ B,ℝ) :=
    (realCarrierAlgebra E).comap (cfcHom hB).toAlgHom
  have hC : IsClosed (C : Set C(spectrum ℝ B,ℝ)) :=
    (realCarrierAlgebra_closed E hE).preimage (cfcHom_continuous hB)
  have hx : Polynomial.toContinuousMapOnAlgHom (spectrum ℝ B) Polynomial.X∈C := by
    change ∀ f ∈ E, (cfcHom hB) (Polynomial.toContinuousMapOnAlgHom (spectrum ℝ B) Polynomial.X) f∈E
    have he : Polynomial.toContinuousMapOnAlgHom (spectrum ℝ B) Polynomial.X=
        (ContinuousMap.id ℝ).restrict (spectrum ℝ B) := by ext x; simp
    rw [he, cfcHom_id hB]
    exact hBE
  have hp : polynomialFunctions (spectrum ℝ B) ≤ C := by
    rw [polynomialFunctions.eq_adjoin_X]
    exact Algebra.adjoin_le (by intro x hx'; rcases hx' with rfl; exact hx)
  have hall : (⊤ : Subalgebra ℝ C(spectrum ℝ B,ℝ))≤C := by
    rw [← polynomialFunctions.topologicalClosure (spectrum ℝ B)]
    exact Subalgebra.topologicalClosure_minimal hp hC
  exact hall (show u∈(⊤ : Subalgebra ℝ C(spectrum ℝ B,ℝ)) from trivial) f hf

/-- The earned closed predicate extends from continuous inputs to ALL genuine scalar L2. -/
theorem scalar_extension_preserves_real_carrier (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (E : Submodule ℝ H) (hE : IsClosed (E : Set H))
    (hBE : ∀ f∈E, B f∈E) (f : H) (hf : f∈E)
    (v : Lp ℝ 2 (boundedVectorMeasure B hB f)) : scalarVectorExtension B hB f v∈E := by
  have hr : ∀ w∈Set.range (continuousScalarMap B hB f), scalarVectorExtension B hB f w∈E := by
    rintro _ ⟨u,rfl⟩
    rw [scalarVectorExtension_continuous]
    exact continuous_cfc_preserves_real_carrier B hB E hE hBE u f hf
  exact (continuousScalarMap_dense B hB f).induction hr
    (hE.preimage (scalarVectorExtension B hB f).continuous) v

/-- Unbounded scalar values are legal exactly when their actual scalar L2 premise is earned. -/
theorem scalar_value_preserves_real_carrier (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (E : Submodule ℝ H) (hE : IsClosed (E : Set H))
    (hBE : ∀ f∈E, B f∈E) (f : H) (hf : f∈E)
    (u : spectrum ℝ B → ℝ) (hu : MemLp u 2 (boundedVectorMeasure B hB f)) :
    scalarVectorValue B hB f u hu∈E :=
  scalar_extension_preserves_real_carrier B hB E hE hBE f hf (hu.toLp u)

end QuantitativeClosures.Completion.Unbounded
