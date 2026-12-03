import QuotientAtlas.Tolerance.Transitivity
import QuotientAtlas.Core.Quotient

/-! A tolerance is the kernel of a map exactly when it is transitive. -/

namespace QuotientAtlas.Tolerance

/-- Realizability as equality after a total map. -/
def KernelRealizable {X : Type} (T : ToleranceRel X) : Prop :=
  ∃ (Q : Type) (q : X → Q), ∀ x y : X, T.r x y ↔ q x = q y

/-- Every map kernel is transitive. -/
theorem kernelRealizable_implies_transitive {X : Type} {T : ToleranceRel X}
    (h : KernelRealizable T) : IsTransitive T := by
  rcases h with ⟨Q, q, hq⟩
  intro x y z hxy hyz
  apply (hq x z).2
  exact ((hq x y).1 hxy).trans ((hq y z).1 hyz)

/-- A transitive tolerance is realized by its canonical quotient-class map. -/
theorem transitive_implies_kernelRealizable {X : Type} {T : ToleranceRel X}
    (hT : IsTransitive T) : KernelRealizable T := by
  let S : Setoid X := toSetoid T hT
  refine ⟨Quotient S, fun x => Quotient.mk S x, ?_⟩
  intro x y
  constructor
  · intro hxy
    exact Quotient.sound (show S.r x y from hxy)
  · intro hxy
    exact (Quotient.exact hxy : S.r x y)

/-- QAT-T13 kernel boundary. -/
theorem kernelRealizable_iff_transitive {X : Type} (T : ToleranceRel X) :
    KernelRealizable T ↔ IsTransitive T := by
  constructor
  · exact kernelRealizable_implies_transitive
  · exact transitive_implies_kernelRealizable

/-- A certified nontransitive tolerance cannot be the kernel of any map. -/
theorem nontransitive_not_kernelRealizable {X : Type} {T : ToleranceRel X}
    (hT : ¬ IsTransitive T) : ¬ KernelRealizable T := by
  intro h
  exact hT (kernelRealizable_implies_transitive h)

end QuotientAtlas.Tolerance
