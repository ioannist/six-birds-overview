import QuotientAtlas.Core.Relation

/-!
# QuotientAtlas.Tolerance.Basic

A tolerance is reflexive and symmetric but is not assumed transitive.  It is
therefore weaker data than a `Setoid` and must not be used as an ordinary
quotient relation without an additional theorem.
-/

namespace QuotientAtlas.Tolerance

/-- Finite-resolution indistinguishability before transitive repair. -/
structure ToleranceRel (X : Type) where
  r : X → X → Prop
  refl : ∀ x : X, r x x
  symm : ∀ {x y : X}, r x y → r y x

/-- Transitivity is separate data, not a field of a tolerance. -/
def IsTransitive {X : Type} (T : ToleranceRel X) : Prop :=
  ∀ ⦃x y z : X⦄, T.r x y → T.r y z → T.r x z

/-- A concrete witness that a tolerance is not transitive. -/
structure TransitivityDefect {X : Type} (T : ToleranceRel X) where
  left : X
  middle : X
  right : X
  left_middle : T.r left middle
  middle_right : T.r middle right
  not_left_right : ¬ T.r left right

/-- A transitive tolerance supplies an ordinary setoid. -/
def toSetoid {X : Type} (T : ToleranceRel X) (hT : IsTransitive T) : Setoid X where
  r := T.r
  iseqv := ⟨T.refl, T.symm, fun hxy hyz => hT hxy hyz⟩

/-- Every setoid can be forgotten to a tolerance. -/
def ofSetoid {X : Type} (S : Setoid X) : ToleranceRel X where
  r := S.r
  refl := S.iseqv.refl
  symm := S.iseqv.symm

/-- Compatibility of a unary operation with a tolerance. -/
def Preserves {X : Type} (T : ToleranceRel X) (F : X → X) : Prop :=
  ∀ ⦃x y : X⦄, T.r x y → T.r (F x) (F y)

end QuotientAtlas.Tolerance
