/-!
# QuotientAtlas.Basic

Phase-0 namespace anchor and frozen project orientation.
-/

namespace QuotientAtlas

universe u v w

/-- Compilation shim (Lean core has no `Equiv`): Mathlib's structure and `≃` notation,
with the `trans` composition used by QAT-T11, placed under `QuotientAtlas` so that the
statements using `≃` are unchanged. -/
structure Equiv (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

@[inherit_doc] infixl:25 " ≃ " => Equiv

/-- Composition of two equivalences. -/
def Equiv.trans {α : Sort u} {β : Sort v} {γ : Sort w} (e : α ≃ β) (f : β ≃ γ) : α ≃ γ where
  toFun := fun x => f.toFun (e.toFun x)
  invFun := fun z => e.invFun (f.invFun z)
  left_inv := fun x => by rw [f.left_inv, e.left_inv]
  right_inv := fun z => by rw [e.right_inv, f.right_inv]

/-- Compilation shim (Lean core has no `Nat.iterate`): Mathlib's iterate, its `f^[n]`
notation, and the unfolding lemma `Function.iterate_succ_apply`, placed under
`QuotientAtlas` so that the lag statements are unchanged. -/
def Nat.iterate {α : Sort u} (op : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => Nat.iterate op n (op a)

@[inherit_doc] notation:max f "^["n"]" => Nat.iterate f n

theorem Function.iterate_succ_apply {α : Sort u} (f : α → α) (n : Nat) (x : α) :
    f^[n.succ] x = f^[n] (f x) := rfl

/-- Compilation shim (Lean core has no `∃!`): Mathlib's `ExistsUnique` definition and
notation, placed under `QuotientAtlas` so that the statement of QAT-T8 is unchanged. -/
def ExistsUnique {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

open Lean in
macro "∃!" xs:explicitBinders ", " b:term : term => do
  return ⟨← expandExplicitBinders ``ExistsUnique xs b⟩

/-- The Atlas reads the relation from a finer interface toward a coarser one. -/
structure ProjectOrientation where
  fineToCoarse : Bool := true

/-- Broad carrier kinds used to block ill-typed quotient comparisons. -/
inductive CarrierKind where
  | state
  | history
  | trajectory
  | distribution
  | algebraElement
  | event
  | subset
  | theoryPackage
  deriving DecidableEq, Repr

end QuotientAtlas
