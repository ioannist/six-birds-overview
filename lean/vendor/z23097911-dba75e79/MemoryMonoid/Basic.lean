import Std
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

universe u

namespace MemoryMonoid

/-- A semantic action on a carrier. -/
abbrev Transformation (α : Type u) := α → α

namespace Transformation

/-- Identity action. -/
def identity : Transformation α := fun x => x

/-- Functional composition: `after` acts after `before`. -/
def comp (after before : Transformation α) : Transformation α :=
  fun x => after (before x)

/-- Chronological composition: first `a`, then `b`. -/
def chronological (a b : Transformation α) : Transformation α :=
  comp b a

@[simp] theorem identity_apply (x : α) : identity x = x := rfl

@[simp] theorem comp_apply (a b : Transformation α) (x : α) :
    comp a b x = a (b x) := rfl

@[simp] theorem chronological_apply (a b : Transformation α) (x : α) :
    chronological a b x = b (a x) := rfl

@[simp] theorem identity_comp (f : Transformation α) :
    comp identity f = f := by
  funext x
  rfl

@[simp] theorem comp_identity (f : Transformation α) :
    comp f identity = f := by
  funext x
  rfl

@[simp] theorem comp_assoc (f g h : Transformation α) :
    comp f (comp g h) = comp (comp f g) h := by
  funext x
  rfl

@[simp] theorem chronological_identity_left (f : Transformation α) :
    chronological identity f = f := by
  exact comp_identity f

@[simp] theorem chronological_identity_right (f : Transformation α) :
    chronological f identity = f := by
  exact identity_comp f

@[simp] theorem chronological_assoc (f g h : Transformation α) :
    chronological (chronological f g) h = chronological f (chronological g h) := by
  funext x
  rfl

/-- The `n`-fold iterate of a transformation. -/
def iterate (f : Transformation α) : Nat → Transformation α
  | 0 => identity
  | n + 1 => comp (iterate f n) f

@[simp] theorem iterate_zero (f : Transformation α) :
    iterate f 0 = identity := rfl

@[simp] theorem iterate_succ (f : Transformation α) (n : Nat) :
    iterate f (n + 1) = comp (iterate f n) f := rfl

@[simp] theorem iterate_zero_apply (f : Transformation α) (x : α) :
    iterate f 0 x = x := rfl

@[simp] theorem iterate_succ_apply (f : Transformation α) (n : Nat) (x : α) :
    iterate f (n + 1) x = iterate f n (f x) := rfl

/-- Every iterate of the identity action is identity. -/
@[simp] theorem iterate_identity (n : Nat) :
    iterate (identity : Transformation α) n = identity := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [iterate_succ, ih]

/-- An iterate commutes with one further application of the same map. -/
theorem iterate_apply_comm
    (f : Transformation α)
    (n : Nat)
    (x : α) :
    iterate f n (f x) = f (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      exact ih (f x)

/-- Iterating for `m+n` steps means iterating for `m` steps and then for
`n` further steps. -/
theorem iterate_add_apply
    (f : Transformation α)
    (m n : Nat)
    (x : α) :
    iterate f (m + n) x = iterate f n (iterate f m x) := by
  induction n generalizing x with
  | zero =>
      simp
  | succ n ih =>
      calc
        iterate f (m + (n + 1)) x =
            iterate f ((m + n) + 1) x := by rw [Nat.add_assoc]
        _ = iterate f (m + n) (f x) := rfl
        _ = iterate f n (iterate f m (f x)) := ih (f x)
        _ = iterate f n (f (iterate f m x)) := by
          rw [iterate_apply_comm]
        _ = iterate f (n + 1) (iterate f m x) := rfl

/-- Function form of `iterate_add_apply`. -/
theorem iterate_add
    (f : Transformation α)
    (m n : Nat) :
    iterate f (m + n) = comp (iterate f n) (iterate f m) := by
  funext x
  exact iterate_add_apply f m n x

end Transformation

/-- A transformation family containing identity and closed under chronological
composition.  This project-owned structure avoids depending on Mathlib's
`Submonoid` while retaining exactly the algebra needed in the finite core. -/
structure TransformationMonoid (α : Type u) where
  Mem : Transformation α → Prop
  identity_mem : Mem Transformation.identity
  comp_mem :
    ∀ {before after : Transformation α},
      Mem before →
      Mem after →
      Mem (Transformation.comp after before)

namespace TransformationMonoid

/-- Every power of an admitted action remains admitted. -/
theorem iterate_mem
    (S : TransformationMonoid α)
    {L : Transformation α}
    (hL : S.Mem L)
    (n : Nat) :
    S.Mem (Transformation.iterate L n) := by
  induction n with
  | zero => exact S.identity_mem
  | succ n ih => exact S.comp_mem hL ih

/-- Every declared action belongs to the indiscrete transformation monoid. -/
def full (α : Type u) : TransformationMonoid α where
  Mem := fun _ => True
  identity_mem := True.intro
  comp_mem := by
    intro before after hBefore hAfter
    exact True.intro

/-- The identity-only transformation monoid. -/
def identityOnly (α : Type u) : TransformationMonoid α where
  Mem := fun L => L = Transformation.identity
  identity_mem := rfl
  comp_mem := by
    intro before after hBefore hAfter
    subst before
    subst after
    simp

/-- The monoid is active when one admitted action is not the identity. -/
def Active (S : TransformationMonoid α) : Prop :=
  ∃ L, S.Mem L ∧ L ≠ Transformation.identity

/-- The monoid is trivial when every admitted action is identity. -/
def Trivial (S : TransformationMonoid α) : Prop :=
  ∀ L, S.Mem L → L = Transformation.identity

end TransformationMonoid

end MemoryMonoid
