import ReceiptGeneration.Recognition

namespace ReceiptGeneration
universe u v

structure PartialConstructor (U : Type u) where
  arity : Nat
  run : (Fin arity → U) → Option U

/-- The Option distinguishes domain failure from every defined result. -/
def ConstructorCongruent {U : Type u} {Q : Type v} (q : U → Q)
    (c : PartialConstructor U) : Prop :=
  ∀ x y, (∀ i, q (x i) = q (y i)) → (c.run x).map q = (c.run y).map q

/-- A supplied section of the reached quotient is enough to construct an
operation. Finite code selects first representatives; no canonicality claimed. -/
def quotientConstructor {U : Type u} {Q : Type v} (q : U → Q) (s : Q → U)
    (c : PartialConstructor U) : (Fin c.arity → Q) → Option Q :=
  fun y => (c.run (fun i => s (y i))).map q

theorem quotientConstructor_commutes {U : Type u} {Q : Type v} (q : U → Q)
    (s : Q → U) (hs : ∀ y, q (s y) = y) (c : PartialConstructor U)
    (hc : ConstructorCongruent q c) (x : Fin c.arity → U) :
    quotientConstructor q s c (fun i => q (x i)) = (c.run x).map q :=
  hc _ _ (fun i => hs (q (x i)))

theorem RG_T2_congruence {U : Type u} {Q : Type v} (q : U → Q)
    (s : Q → U) (hs : ∀ y, q (s y) = y) (c : PartialConstructor U) :
    ConstructorCongruent q c ↔
      ∃ f : (Fin c.arity → Q) → Option Q,
        ∀ x, f (fun i => q (x i)) = (c.run x).map q := by
  constructor
  · intro h
    exact ⟨quotientConstructor q s c, quotientConstructor_commutes q s hs c h⟩
  · rintro ⟨f,hf⟩ x y hxy
    rw [← hf x, ← hf y]
    exact congrArg f (funext hxy)

theorem congruence_domain {U : Type u} {Q : Type v} (q : U → Q)
    (c : PartialConstructor U) (hc : ConstructorCongruent q c)
    (x y : Fin c.arity → U) (hxy : ∀ i, q (x i) = q (y i)) :
    c.run x = none ↔ c.run y = none := by
  have h := hc x y hxy
  cases hx : c.run x <;> cases hy : c.run y <;> simp_all

theorem descended_operation_unique {U : Type u} {Q : Type v} (q : U → Q)
    (s : Q → U) (hs : ∀ y, q (s y) = y) (c : PartialConstructor U)
    (f g : (Fin c.arity → Q) → Option Q)
    (hf : ∀ x, f (fun i => q (x i)) = (c.run x).map q)
    (hg : ∀ x, g (fun i => q (x i)) = (c.run x).map q) : f = g := by
  funext ys
  have hq : (fun i => q (s (ys i))) = ys := funext (fun i => hs (ys i))
  have e := (hf (fun i => s (ys i))).trans (hg (fun i => s (ys i))).symm
  simpa only [hq] using e

end ReceiptGeneration
