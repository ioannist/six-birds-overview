/-!
# LessMore.Algebra.Signature

A deliberately small one-sorted finitary universal-algebra kernel.  It is
Mathlib-free and uses only Lean's core dependent function and finite-index
machinery.
-/

namespace LessMore.Algebra

universe u v w x

/-- A one-sorted finitary signature. -/
structure Signature where
  Op : Type u
  arity : Op → Nat

/-- An interpretation of a finitary signature on a carrier. -/
structure Alg (Sg : Signature) (A : Type v) where
  interp : (o : Sg.Op) → (Fin (Sg.arity o) → A) → A

/-- A homomorphism of algebras in a common signature. -/
structure AlgHom {Sg : Signature} {A : Type v} {B : Type w}
    (SA : Alg Sg A) (SB : Alg Sg B) where
  toFun : A → B
  map_op : ∀ (o : Sg.Op) (xs : Fin (Sg.arity o) → A),
    toFun (SA.interp o xs) = SB.interp o (fun i => toFun (xs i))

instance {Sg : Signature} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} :
    CoeFun (AlgHom SA SB) (fun _ => A → B) :=
  ⟨AlgHom.toFun⟩

/-- Algebra homomorphisms are determined by their underlying functions. -/
@[ext] theorem AlgHom.ext {Sg : Signature} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} {f g : AlgHom SA SB}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Identity algebra homomorphism. -/
def AlgHom.id {Sg : Signature} {A : Type v} (SA : Alg Sg A) : AlgHom SA SA where
  toFun := fun x => x
  map_op := by
    intro _ _
    rfl

/-- Composition of algebra homomorphisms. -/
def AlgHom.comp {Sg : Signature} {A : Type v} {B : Type w} {C : Type x}
    {SA : Alg Sg A} {SB : Alg Sg B} {SC : Alg Sg C}
    (g : AlgHom SB SC) (f : AlgHom SA SB) : AlgHom SA SC where
  toFun := fun a => g (f a)
  map_op := by
    intro o xs
    calc
      g (f (SA.interp o xs)) = g (SB.interp o (fun i => f (xs i))) :=
        congrArg g (f.map_op o xs)
      _ = SC.interp o (fun i => g (f (xs i))) := g.map_op o (fun i => f (xs i))

/-- A homomorphism together with a surjectivity certificate. -/
structure SurjectiveAlgHom {Sg : Signature} {A : Type v} {B : Type w}
    (SA : Alg Sg A) (SB : Alg Sg B) extends AlgHom SA SB where
  surjective : Function.Surjective toFun

instance {Sg : Signature} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} :
    CoeFun (SurjectiveAlgHom SA SB) (fun _ => A → B) :=
  ⟨fun h => h.toFun⟩

end LessMore.Algebra
