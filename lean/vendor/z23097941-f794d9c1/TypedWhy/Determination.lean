import TypedWhy.Basic
namespace TypedWhy
universe u v w

def Reached {X : Type u} {Y : Type v} (q : X → Y) :=
  { y : Y // ∃ x, q x = y }

def toReached {X : Type u} {Y : Type v} (q : X → Y) (x : X) : Reached q :=
  ⟨q x, ⟨x, rfl⟩⟩

def Factors {X : Type u} {B : Type v} {Y : Type w} (q : X → B) (h : X → Y) : Prop :=
  ∃ f : Reached q → Y, ∀ x, f (toReached q x) = h x

def FiberConstant {X : Type u} {B : Type v} {Y : Type w}
    (q : X → B) (h : X → Y) : Prop :=
  ∀ x y, q x = q y → h x = h y

structure SplitPair {X : Type u} {B : Type v} {Y : Type w}
    (q : X → B) (h : X → Y) where
  left : X
  right : X
  same : q left = q right
  split : h left ≠ h right

def PartialCongruent {X : Type u} {Q : Type v} (q : X → Q)
    (arity : Nat) (run : (Fin arity → X) → Option X) : Prop :=
  ∀ x y, (∀ i, q (x i) = q (y i)) → (run x).map q = (run y).map q

end TypedWhy
