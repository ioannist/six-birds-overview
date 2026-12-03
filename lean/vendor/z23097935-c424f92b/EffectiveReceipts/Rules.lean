import EffectiveReceipts.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold

/-! Finitary semantic rules. No decidability or effectivity of the rule relation
or seed predicate is assumed. Nat is the primary effective carrier; this purely
semantic core also works for any explicitly supplied type, including Empty. -/
namespace EffectiveReceipts
universe u
variable {α : Type u}

abbrev RuleSystem (α : Type u) := Finset α → α → Prop

/-- Non-inflationary immediate consequence relation. -/
def oneStep (G : RuleSystem α) (X : Set α) : Set α :=
  {r | ∃ F, G F r ∧ ∀ x ∈ F, x ∈ X}

/-- The stage transformer retains old records, including the supplied seeds. -/
def advance (G : RuleSystem α) (X : Set α) : Set α := X ∪ oneStep G X

def RuleClosed (G : RuleSystem α) (X : Set α) : Prop :=
  ∀ F r, G F r → (∀ x ∈ F, x ∈ X) → r ∈ X

def RulesLE (G H : RuleSystem α) : Prop := ∀ F r, G F r → H F r

theorem oneStep_mono (G : RuleSystem α) {X Y : Set α} (h : X ⊆ Y) :
    oneStep G X ⊆ oneStep G Y := by
  rintro r ⟨F, hF, hp⟩
  exact ⟨F, hF, fun x hx => h (hp x hx)⟩

theorem advance_extensive (G : RuleSystem α) (X : Set α) : X ⊆ advance G X :=
  fun _ hx => Or.inl hx

theorem advance_mono (G : RuleSystem α) {X Y : Set α} (h : X ⊆ Y) :
    advance G X ⊆ advance G Y := by
  intro r hr
  rcases hr with hr | hr
  · exact Or.inl (h hr)
  · exact Or.inr (oneStep_mono G h hr)

theorem ruleClosed_iff_oneStep_subset (G : RuleSystem α) (X : Set α) :
    RuleClosed G X ↔ oneStep G X ⊆ X := by
  constructor
  · rintro h r ⟨F, hg, hp⟩
    exact h F r hg hp
  · intro h F r hg hp
    exact h ⟨F, hg, hp⟩

theorem ruleClosed_iff_advance_eq (G : RuleSystem α) (X : Set α) :
    RuleClosed G X ↔ advance G X = X := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · intro r hr
      rcases hr with hx | ⟨F, hg, hp⟩
      · exact hx
      · exact h F r hg hp
    · exact advance_extensive G X
  · intro h F r hg hp
    have : r ∈ advance G X := Or.inr ⟨F, hg, hp⟩
    simpa only [h] using this

end EffectiveReceipts
