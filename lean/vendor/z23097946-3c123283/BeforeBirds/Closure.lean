import BeforeBirds.Basic

/-! Predicate-valued closure operators for fixed packages. -/
namespace BeforeBirds

structure PredicateClosure (α : Type u) where
  apply : (α → Prop) → α → Prop
  extensive : ∀ (s : α → Prop) (x : α), s x → apply s x
  monotone : ∀ {s t : α → Prop}, (∀ x, s x → t x) → ∀ x, apply s x → apply t x
  idempotent : ∀ (s : α → Prop) (x : α), apply (apply s) x ↔ apply s x

namespace PredicateClosure

instance : CoeFun (PredicateClosure α) (fun _ => (α → Prop) → α → Prop) where
  coe C := C.apply

theorem output_closed (C : PredicateClosure α) (s : α → Prop) (x : α) :
    C (C s) x ↔ C s x :=
  C.idempotent s x

end PredicateClosure
end BeforeBirds
