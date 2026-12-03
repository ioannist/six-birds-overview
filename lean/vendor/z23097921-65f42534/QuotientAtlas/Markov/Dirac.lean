import QuotientAtlas.Markov.Lumpability
import QuotientAtlas.Algebra.UnaryDynamics

/-!
# QuotientAtlas.Markov.Dirac

The deterministic specialization of strong lumpability.
-/

namespace QuotientAtlas.Markov

universe u v

/-- Strong lumpability of the Dirac kernel of `F`, written without arithmetic:
same source block implies the deterministic images occupy the same block. -/
def DiracStrongLumpable {X : Type u} {B : Type v}
    (q : X → B) (F : X → X) : Prop :=
  ∀ ⦃x y : X⦄, q x = q y → q (F x) = q (F y)

/-- The Dirac-kernel condition is exactly deterministic stability of the
kernel relation of the partition. -/
theorem diracStrongLumpable_iff_stable
    {X : Type} {B : Type} (q : X → B) (F : X → X) :
    DiracStrongLumpable q F ↔
      LessMore.Dynamics.FStable F (QuotientAtlas.KernelRel q) := by
  rfl

/-- IMP-008: deterministic stability and Dirac strong lumpability are the same
condition. -/
theorem QAT_T4_dirac_specialization
    {X : Type} {B : Type} (q : X → B) (F : X → X) :
    DiracStrongLumpable q F ↔
      QuotientAtlas.Algebra.IsUnaryCongruence F (QuotientAtlas.kernelSetoid q) := by
  exact (diracStrongLumpable_iff_stable q F).trans
    (QuotientAtlas.Algebra.unaryCongruence_iff_stable F
      (QuotientAtlas.kernelSetoid q)).symm

end QuotientAtlas.Markov
