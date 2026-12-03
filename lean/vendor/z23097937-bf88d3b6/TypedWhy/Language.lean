import TypedWhy.Scope
namespace TypedWhy
universe u v

/-- IDs entering the finite serializer, before type checking. -/
inductive RawQuery where
  | atom (index : Nat) (positive : Bool)
  | valueEq (observation value : Nat)
  | readoutEq (left right : Nat)
  deriving DecidableEq, Repr

/-- Observation output sorts have fixed finite cardinalities. -/
inductive Query (n : Nat) (O : Type v) (width : O → Nat) : Type v where
  | atom (a : Fin n) (positive : Bool)
  | valueEq (o : O) (value : Fin (width o))
  | readoutEq (left right : O) (sameSort : width left = width right)

structure Interpretation (M : Type u) (n : Nat) (O : Type v) (width : O → Nat) where
  atom : M → Fin n → Bool
  observation : (o : O) → M → Option (Fin (width o))

def Query.eval {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (I : Interpretation M n O width) : Query n O width → M → Option Bool
  | .atom a positive, m => some (if positive then I.atom m a else !(I.atom m a))
  | .valueEq o value, m => (I.observation o m).map (fun w => decide (w.val = value.val))
  | .readoutEq left right _, m => do
      let a ← I.observation left m
      let b ← I.observation right m
      pure (decide (a.val = b.val))

/-- A total-on-scope interpretation has a supplied Boolean value and equation. -/
structure ReadyQuery {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width) where
  truth : M → Bool
  agrees : ∀ m, S.admitted m = true → q.eval I m = some (truth m)

theorem atom_eval_defined {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (I : Interpretation M n O width) (a : Fin n) (positive : Bool) (m : M) :
    (Query.atom a positive).eval I m =
      some (if positive then I.atom m a else !(I.atom m a)) := rfl

end TypedWhy
