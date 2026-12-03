import Mathlib.Data.Set.Basic

namespace SPT

universe u

variable {α : Type u}

def Idempotent (e : α → α) : Prop := ∀ x, e (e x) = e x

def Fix (e : α → α) := {x : α // e x = x}

def i {e : α → α} : Fix e → α := Subtype.val

def r {e : α → α} (h : Idempotent e) : α → Fix e := fun x => ⟨e x, h x⟩

theorem r_comp_i {e : α → α} (h : Idempotent e) : (r (e := e) h) ∘ (i (e := e)) = id := by
  funext x
  apply Subtype.ext
  simp [Function.comp, r, i, id, x.property]

theorem i_comp_r {e : α → α} (h : Idempotent e) : (i (e := e)) ∘ (r (e := e) h) = e := by
  funext x
  rfl

/-- Splitting follows from a retraction, independently of the names chosen. -/
theorem idempotent_of_retraction {β : Type*} (q : α → β) (j : β → α)
    (h : ∀ y, q (j y) = y) : Idempotent (j ∘ q) := by
  intro x
  change j (q (j (q x))) = j (q x)
  rw [h]

end SPT
