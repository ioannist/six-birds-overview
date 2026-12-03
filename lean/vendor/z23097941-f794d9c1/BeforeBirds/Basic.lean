/-!
# Basic finite identifiers and explicit bijections

The project keeps its equivalences explicit and Mathlib-free.  Phase 5 adds the
small identity, inverse, injectivity, and surjectivity lemmas needed to derive
presentation invariance from primitive transport data.
-/
namespace BeforeBirds

abbrev PackageId := Nat
abbrev ExtensionId := Nat
abbrev SourceId := Nat
abbrev ResourceId := Nat
abbrev BridgeId := Nat
abbrev AuditId := Nat
abbrev ResidualId := Nat
abbrev NonclaimId := Nat

inductive PurchaseKind where
  | semantic
  | operationalEnablement
  | recognition
  deriving Repr, DecidableEq, BEq

inductive CurrentDisposition where
  | proposed
  | accepted
  | failed
  | revoked
  | refunded
  | withdrawn
  | discharged
  | compiled
  deriving Repr, DecidableEq, BEq

inductive ReceiptTiming where
  | prospective
  | retrospective
  deriving Repr, DecidableEq, BEq

/-- An explicit equivalence record, kept Mathlib-free. -/
structure Bijection (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Bijection

/-- Identity presentation. -/
def refl (α : Type u) : Bijection α α where
  toFun := id
  invFun := id
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Reverse a presentation equivalence. -/
def symm (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- The forward map of an explicit bijection is injective. -/
theorem injective (e : Bijection α β) {x y : α}
    (h : e.toFun x = e.toFun y) : x = y := by
  calc
    x = e.invFun (e.toFun x) := (e.left_inv x).symm
    _ = e.invFun (e.toFun y) := congrArg e.invFun h
    _ = y := e.left_inv y

/-- The forward map of an explicit bijection is surjective. -/
theorem surjective (e : Bijection α β) (y : β) :
    ∃ x : α, e.toFun x = y :=
  ⟨e.invFun y, e.right_inv y⟩

def transport (e : Bijection α β) (p : α → Prop) : β → Prop :=
  fun y => p (e.invFun y)

@[simp] theorem transport_toFun (e : Bijection α β) (p : α → Prop) (x : α) :
    e.transport p (e.toFun x) ↔ p x := by
  simp [transport, e.left_inv]

@[simp] theorem symm_toFun_toFun (e : Bijection α β) (x : α) :
    e.symm.toFun (e.toFun x) = x :=
  e.left_inv x

@[simp] theorem toFun_symm_toFun (e : Bijection α β) (y : β) :
    e.toFun (e.symm.toFun y) = y :=
  e.right_inv y

end Bijection
end BeforeBirds
