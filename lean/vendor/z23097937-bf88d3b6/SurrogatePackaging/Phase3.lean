import SurrogatePackaging.Phase2
import SurrogatePackaging.BlockAlgebra
import SurrogatePackaging.Propagation
import SurrogatePackaging.PositiveMask
import SurrogatePackaging.MatrixDiagrams
import SurrogatePackaging.Phase3Controls

namespace SurrogatePackaging
noncomputable section
open scoped ComplexOrder
open MatrixSupport
attribute [local instance] Classical.propDecidable
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- SPT-T4 family anchor. No product law, optimizer, decomposition or inverse is
assumed as input: every object and proof is constructed in the imported modules. -/
theorem SPT_T4_matrix_support_and_generated_block_algebra (T : Tolerance X) :
    (∀ r s : BinaryRelation X,
      productSpan (support r) (support s) = support (relationComp r s)) ∧
    (MultiplicationClosed T.r ↔ Transitive T.r) ∧
    generatedAlgebra T = componentAlgebra T ∧
    Nonempty (componentAlgebra T ≃ₐ[ℂ] Blocks T) ∧
    Nonempty ((Component T → ℂ) ≃ₐ[ℂ] center T) :=
  ⟨product_support,multiplicationClosed_iff_transitive T.r,
    generatedAlgebra_eq_components T,⟨blockEquiv T⟩,⟨centerEquiv T⟩⟩

/-- SPT-T5 exposes the actual incidence map and both exact converse gates. The
nonempty propagation theorem and the all-level mask classification are separate
public anchors; empty propagation is explicitly zero. -/
theorem SPT_T5_matrix_map_classes (f : X → Y) :
    CompletelyPositive (pushLinear f) ∧
    ((∀ A B, push f (A * B) = push f A * push f B) ↔ Function.Injective f) ∧
    (push f 1 = 1 ↔ Function.Bijective f) :=
  ⟨push_completelyPositive f,multiplicative_iff_injective f,unital_iff_bijective f⟩

end
end SurrogatePackaging
