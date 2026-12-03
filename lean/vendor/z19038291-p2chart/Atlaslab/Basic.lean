namespace Atlaslab

universe u v

def IsIdempotent {α : Type u} (f : α → α) : Prop :=
  ∀ x, f (f x) = f x

theorem split_idempotent {α : Type u} {β : Type v} (r : α → β) (s : β → α)
    (h : Function.LeftInverse r s) :
    IsIdempotent (s ∘ r) := by
  intro x
  show s (r (s (r x))) = s (r x)
  rw [h (r x)]

theorem split_image_fixed {α : Type u} {β : Type v} (r : α → β) (s : β → α)
    (h : Function.LeftInverse r s) (y : β) :
    (s ∘ r) (s y) = s y := by
  show s (r (s y)) = s y
  rw [h y]

theorem split_fixed_factorization {α : Type u} {β : Type v} (r : α → β) (s : β → α)
    (x : α) (hx : (s ∘ r) x = x) :
    ∃ y : β, x = s y := by
  refine ⟨r x, ?_⟩
  simpa using hx.symm

/-- Fixed points are precisely the image of the section, under the split law. -/
theorem split_fixed_iff_image {α : Type u} {β : Type v} (r : α → β) (s : β → α)
    (h : Function.LeftInverse r s) (x : α) :
    (s ∘ r) x = x ↔ ∃ y : β, x = s y := by
  constructor
  · exact split_fixed_factorization r s x
  · intro ⟨y, hy⟩
    rw [hy]
    exact split_image_fixed r s h y

/-- Iteration with zero depth equal to the identity. -/
def evolve {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (evolve f n x)

/-- Exact descent at one step propagates to every stage.
The commuting relation is an explicit premise, not a consequence of packaging. -/
theorem iterate_descent_compatibility {α : Type u} {β : Type v}
    (r : α → β) (f : α → α) (l : β → β)
    (h : ∀ x, r (f x) = l (r x)) (n : Nat) (x : α) :
    r (evolve f n x) = evolve l n (r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (h (evolve f n x)).trans (congrArg l ih)

/-- E = s ∘ r ∘ f is idempotent if the descended law is idempotent.
A split pair alone does not make the dynamics-containing E idempotent. -/
theorem staged_packaging_idempotent {α : Type u} {β : Type v}
    (r : α → β) (s : β → α) (f : α → α) (l : β → β)
    (hs : Function.LeftInverse r s) (hd : ∀ x, r (f x) = l (r x))
    (hl : IsIdempotent l) : IsIdempotent (s ∘ r ∘ f) := by
  intro x
  show s (r (f (s (r (f x))))) = s (r (f x))
  rw [hd, hs, hd, hl]

/-- Every idempotent splits through its actual fixed-point carrier. -/
def fixedRetraction {α : Type u} (f : α → α) (h : IsIdempotent f)
    (x : α) : {y : α // f y = y} := ⟨f x, h x⟩

theorem fixedRetraction_leftInverse {α : Type u} (f : α → α)
    (h : IsIdempotent f) :
    Function.LeftInverse (fixedRetraction f h) (fun y : {x : α // f x = x} => y.val) := by
  intro y
  apply Subtype.ext
  exact y.property

theorem fixedRetraction_factorization {α : Type u} (f : α → α)
    (h : IsIdempotent f) (x : α) :
    (fixedRetraction f h x).val = f x := rfl

end Atlaslab
