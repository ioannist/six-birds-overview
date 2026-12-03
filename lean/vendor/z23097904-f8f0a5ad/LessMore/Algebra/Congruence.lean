import LessMore.Algebra.Signature

/-!
# LessMore.Algebra.Congruence

Congruences and kernel congruences of algebra homomorphisms.
-/

namespace LessMore.Algebra

universe u v w

/-- An equivalence relation compatible with every basic operation. -/
structure Congruence {Sg : Signature} {A : Type v} (SA : Alg Sg A) where
  rel : A → A → Prop
  iseqv : Equivalence rel
  compatible : ∀ (o : Sg.Op) (xs ys : Fin (Sg.arity o) → A),
    (∀ i, rel (xs i) (ys i)) → rel (SA.interp o xs) (SA.interp o ys)

/-- The underlying setoid of a congruence. -/
def Congruence.toSetoid {Sg : Signature} {A : Type v} {SA : Alg Sg A}
    (C : Congruence SA) : Setoid A where
  r := C.rel
  iseqv := C.iseqv

/-- Inclusion order on congruences: the right relation identifies at least as
many pairs. -/
def Congruence.Refines {Sg : Signature} {A : Type v} {SA : Alg Sg A}
    (C D : Congruence SA) : Prop :=
  ∀ x y, C.rel x y → D.rel x y

/-- Reflexivity of congruence inclusion. -/
theorem Congruence.refines_refl {Sg : Signature} {A : Type v} {SA : Alg Sg A}
    (C : Congruence SA) : C.Refines C := by
  intro _ _ h
  exact h

/-- Transitivity of congruence inclusion. -/
theorem Congruence.refines_trans {Sg : Signature} {A : Type v} {SA : Alg Sg A}
    {C D E : Congruence SA} : C.Refines D → D.Refines E → C.Refines E := by
  intro hCD hDE x y hxy
  exact hDE x y (hCD x y hxy)

/-- The kernel of an algebra homomorphism is a congruence. -/
def kernelCongruence {Sg : Signature} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} (h : AlgHom SA SB) : Congruence SA where
  rel := fun x y => h x = h y
  iseqv := by
    constructor
    · intro x
      rfl
    · intro x y hxy
      exact hxy.symm
    · intro x y z hxy hyz
      exact hxy.trans hyz
  compatible := by
    intro o xs ys hxy
    change h (SA.interp o xs) = h (SA.interp o ys)
    calc
      h (SA.interp o xs) = SB.interp o (fun i => h (xs i)) := h.map_op o xs
      _ = SB.interp o (fun i => h (ys i)) := by
        apply congrArg (SB.interp o)
        funext i
        exact hxy i
      _ = h (SA.interp o ys) := (h.map_op o ys).symm

end LessMore.Algebra
