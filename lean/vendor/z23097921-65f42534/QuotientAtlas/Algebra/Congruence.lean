import QuotientAtlas.Algebra.Signature
import LessMore.Algebra.Congruence

/-!
# QuotientAtlas.Algebra.Congruence

An algebraic congruence is not merely an equivalence relation: every declared
basic operation must respect it coordinatewise.
-/

namespace QuotientAtlas.Algebra

universe u v w

/-- Project compatibility name for the Paper-1 congruence structure. -/
abbrev AlgebraicCongruence {Sg : Signature} {A : Type v} (SA : Alg Sg A) :=
  LessMore.Algebra.Congruence SA

/-- The underlying relation of every algebraic congruence is an equivalence. -/
theorem algebraicCongruence_is_equivalence {Sg : Signature} {A : Type v}
    {SA : Alg Sg A} (C : AlgebraicCongruence SA) : Equivalence C.rel :=
  C.iseqv

/-- The kernel of an algebra homomorphism is an algebraic congruence. -/
def kernelCongruence {Sg : Signature} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} (h : AlgHom SA SB) :
    AlgebraicCongruence SA :=
  LessMore.Algebra.kernelCongruence h

/-- Operation compatibility is the extra datum beyond bare equivalence. -/
def OperationCompatible {Sg : Signature} {A : Type v}
    (SA : Alg Sg A) (R : A → A → Prop) : Prop :=
  ∀ (o : Sg.Op) (xs ys : Fin (Sg.arity o) → A),
    (∀ i, R (xs i) (ys i)) → R (SA.interp o xs) (SA.interp o ys)

/-- Equivalence plus operation compatibility packages into a congruence. -/
def congruenceOfEquivalenceCompatibility {Sg : Signature} {A : Type v}
    (SA : Alg Sg A) (R : A → A → Prop)
    (hEq : Equivalence R) (hCompat : OperationCompatible SA R) :
    AlgebraicCongruence SA where
  rel := R
  iseqv := hEq
  compatible := hCompat

/-- The defining normal form for algebraic congruence. -/
theorem congruence_normal_form {Sg : Signature} {A : Type v}
    (SA : Alg Sg A) (R : A → A → Prop) :
    (∃ C : AlgebraicCongruence SA, C.rel = R) ↔
      Equivalence R ∧ OperationCompatible SA R := by
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.iseqv, C.compatible⟩
  · rintro ⟨hEq, hCompat⟩
    exact ⟨congruenceOfEquivalenceCompatibility SA R hEq hCompat, rfl⟩

end QuotientAtlas.Algebra
