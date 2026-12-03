import SixBirdsSAU.Framework.Profile

/-!
Typed descent conventions from the SAU definition bank.

There is intentionally no theorem-facing bare descent relation here. The
subscript type determines the meaning: quotient, bridge, or lower theory.
-/

namespace SixBirdsSAU
namespace Framework

structure QuotientMap (α : Type u) (β : Type v) where
  map : α → β

structure Bridge (α : Type u) (β : Type v) where
  map : α → β
  gate : PaperGateStatus

structure LowerTheoryMap (α : Type u) (β : Type v) where
  /-- Representation of a lower object in the promoted carrier. -/
  map : β → α

/-- A readout descends when it factors through the whole lower interface.
For an update G, use the readout q.map ∘ G. Merely having a shadow is weaker.
-/
def DescendsThroughQuotient {α : Type u} {β : Type v} {γ : Type w}
    (q : QuotientMap α β) (readout : α → γ) (lower : β → γ) : Prop :=
  ∀ x, readout x = lower (q.map x)

def DescendsThroughBridge {α : Type u} {β : Type v}
    (B : Bridge α β) (x : α) (y : β) : Prop :=
  B.gate = PaperGateStatus.pass ∧ B.map x = y

def DescendsToLowerTheory {α : Type u} {β : Type v}
    (T0 : LowerTheoryMap α β) (x : α) (y : β) : Prop :=
  T0.map y = x

def DoesNotDescendThroughQuotient {α : Type u} {β : Type v} {γ : Type w}
    (q : QuotientMap α β) (readout : α → γ) : Prop :=
  ¬ ∃ lower, DescendsThroughQuotient q readout lower

def DoesNotDescendThroughBridge {α : Type u} {β : Type v}
    (B : Bridge α β) (x : α) : Prop :=
  ∀ y, ¬ DescendsThroughBridge B x y

def DoesNotDescendToLowerTheory {α : Type u} {β : Type v}
    (T0 : LowerTheoryMap α β) (x : α) : Prop :=
  ∀ y, ¬ DescendsToLowerTheory T0 x y

def AuditGate (status : PaperGateStatus) : Prop := status = PaperGateStatus.pass

theorem split_pair_nondescends {α : Type u} {β : Type v} {γ : Type w}
    (q : QuotientMap α β) (readout : α → γ) (a b : α)
    (same : q.map a = q.map b) (split : readout a ≠ readout b) :
    DoesNotDescendThroughQuotient q readout := by
  rintro ⟨lower, h⟩
  apply split
  rw [h a, same, ← h b]

/-- Exact update descent has the same lower carrier as domain and codomain. -/
def ExactUpdateDescends {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) : Prop :=
  ∃ lower : β → β, ∀ x, q (update x) = lower (q x)

/-- Membership in the source definition bank's set-valued split defect. -/
def UpdateSplitDefect {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) (pair : α × α) : Prop :=
  q pair.1 = q pair.2 ∧ q (update pair.1) ≠ q (update pair.2)

/-- Unlike general readouts into an empty output type, an update needs no
inhabitation or surjectivity assumption: outside the image use the input itself.
-/
theorem exact_update_descent_iff_fiber_constant {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) :
    ExactUpdateDescends q update ↔
      ∀ x y, q x = q y → q (update x) = q (update y) := by
  constructor
  · rintro ⟨lower, commutes⟩ x y same
    rw [commutes x, same, ← commutes y]
  · intro compatible
    classical
    let lower : β → β := fun y =>
      if preimage : ∃ x, q x = y then q (update (Classical.choose preimage)) else y
    refine ⟨lower, ?_⟩
    intro x
    have preimage : ∃ a, q a = q x := ⟨x, rfl⟩
    change q (update x) = (if h : ∃ a, q a = q x then
      q (update (Classical.choose h)) else q x)
    rw [dif_pos preimage]
    exact compatible x (Classical.choose preimage) (Classical.choose_spec preimage).symm

theorem exact_update_descent_iff_no_split {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) :
    ExactUpdateDescends q update ↔
      ¬ ∃ x y, q x = q y ∧ q (update x) ≠ q (update y) := by
  rw [exact_update_descent_iff_fiber_constant]
  constructor
  · intro compatible
    rintro ⟨x, y, same, different⟩
    exact different (compatible x y same)
  · intro noSplit x y same
    apply Classical.byContradiction
    intro different
    exact noSplit ⟨x, y, same, different⟩

theorem exact_update_descent_iff_defect_empty {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) :
    ExactUpdateDescends q update ↔ ∀ pair, ¬ UpdateSplitDefect q update pair := by
  rw [exact_update_descent_iff_no_split]
  constructor
  · intro noSplit pair defect
    exact noSplit ⟨pair.1, pair.2, defect⟩
  · intro emptyDefect
    rintro ⟨x, y, defect⟩
    exact emptyDefect (x, y) defect

theorem descended_update_unique_on_image {α : Type u} {β : Type v}
    (q : α → β) (update : α → α) (lower₁ lower₂ : β → β)
    (commutes₁ : ∀ x, q (update x) = lower₁ (q x))
    (commutes₂ : ∀ x, q (update x) = lower₂ (q x))
    (y : β) (inImage : ∃ x, q x = y) : lower₁ y = lower₂ y := by
  obtain ⟨x, rfl⟩ := inImage
  exact (commutes₁ x).symm.trans (commutes₂ x)

theorem descended_update_unique_of_surjective {α : Type u} {β : Type v}
    (q : α → β) (surjective : ∀ y, ∃ x, q x = y) (update : α → α)
    (lower₁ lower₂ : β → β)
    (commutes₁ : ∀ x, q (update x) = lower₁ (q x))
    (commutes₂ : ∀ x, q (update x) = lower₂ (q x)) : lower₁ = lower₂ := by
  funext y
  exact descended_update_unique_on_image q update lower₁ lower₂ commutes₁ commutes₂
    y (surjective y)

end Framework
end SixBirdsSAU
