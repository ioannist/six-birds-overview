import QuotientAtlas.Core.Relation
import QuotientAtlas.Adapters.LessMore

/-!
# QuotientAtlas.Core.Lens

A lens remains a total map.  Reached images are inherited from Paper 1's
finite-map core so no theorem depends on unreachable codomain points.
-/

namespace QuotientAtlas

open SixBirdsIII

abbrev Lens (X Q : Type) := X → Q
abbrev Reached {X Q : Type} (q : Lens X Q) := ImageOf q

/-- The canonical reached value of a carrier point. -/
abbrev reachedValue {X Q : Type} (q : Lens X Q) (x : X) : Reached q :=
  qImage q x

/-- Pairing two lenses gives their set-theoretic common refinement. -/
def pairLens {X Q₁ Q₂ : Type} (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) :
    Lens X (Q₁ × Q₂) :=
  fun x => (q₁ x, q₂ x)

/-- Equality under the pair lens is intersection of the two kernel relations. -/
theorem pairLens_eq_iff {X Q₁ Q₂ : Type} (q₁ : Lens X Q₁) (q₂ : Lens X Q₂)
    (x y : X) :
    pairLens q₁ q₂ x = pairLens q₁ q₂ y ↔
      q₁ x = q₁ y ∧ q₂ x = q₂ y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂

end QuotientAtlas
