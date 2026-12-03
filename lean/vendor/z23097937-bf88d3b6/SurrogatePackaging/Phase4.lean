import SurrogatePackaging.Phase3
import SurrogatePackaging.Phase4Controls
import SurrogatePackaging.SharpnessAllN
import SurrogatePackaging.RecoveryDiagram

namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable

/-- SPT-T6 exposes constructed path minima and their two different triangle
laws, not a record whose fields assume an optimum or a universal property. -/
theorem SPT_T6_metric_enriched_completions {X : Type} [Fintype X]
    (d : Dissimilarity X) :
    PathCompletion.TriangleLaw .additive (PathCompletion.additive d) ∧
    PathCompletion.TriangleLaw .bottleneck (PathCompletion.bottleneck d) ∧
    (∀ x y, (PathCompletion.bottleneck d).dist x y ≤ (PathCompletion.additive d).dist x y) ∧
    (∀ x y, (PathCompletion.additive d).dist x y ≤ d.dist x y) :=
  ⟨PathCompletion.completion_triangle .additive d,
   PathCompletion.completion_triangle .bottleneck d,
   PathCompletion.bottleneck_le_additive d,PathCompletion.distance_le_input .additive d⟩

/-- The recovery statement exhibits both covariant and contravariant branches.
Higher clique and matrix objects are not identified with the component set. -/
theorem SPT_T7_exact_recovery_and_variance {X : Type} [Fintype X] [DecidableEq X]
    (T : Tolerance X) :
    Nonempty (Homology (clique T) 0 ≃ₗ[F2] FreeF2 (Component T)) ∧
    Nonempty (MatrixSupport.componentAlgebra T ≃ₐ[ℂ] MatrixSupport.Blocks T) ∧
    Nonempty ((Component T → ℂ) ≃ₐ[ℂ] MatrixSupport.center T) :=
  ⟨⟨H0.linearEquiv T⟩,⟨MatrixSupport.blockEquiv T⟩,⟨MatrixSupport.centerEquiv T⟩⟩

/-- Phase-4 finality is only a phase boundary, not a Phase-5 persistence result. -/
theorem SPT_T7_completion_component_recovery {X : Type} [Fintype X]
    (m : PathCompletion.Mode) (d : Dissimilarity X) (e : Scale) :
    Nonempty (_root_.Equiv (Component ((PathCompletion.completion m d).threshold e))
      (Component (d.threshold e))) :=
  ⟨Recovery.completionComponentEquiv m d e⟩
end
end SurrogatePackaging
