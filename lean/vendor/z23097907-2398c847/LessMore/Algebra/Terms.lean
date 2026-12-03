import LessMore.Algebra.Signature

/-!
# LessMore.Algebra.Terms

Terms, equations, and the homomorphism-preservation theorem.  The decisive
result is `equation_holds_of_surjective_hom`: every equation valid in a source
algebra remains valid in a surjective homomorphic image.
-/

namespace LessMore.Algebra

universe u v w x

/-- Finitary terms over a variable type. -/
inductive Term (Sg : Signature) (V : Type x) where
  | var : V → Term Sg V
  | app : (o : Sg.Op) → (Fin (Sg.arity o) → Term Sg V) → Term Sg V

namespace Term

/-- Evaluate a term in an algebra under a variable assignment. -/
def eval {Sg : Signature} {V : Type x} {A : Type v}
    (SA : Alg Sg A) (ρ : V → A) : Term Sg V → A
  | var a => ρ a
  | app o args => SA.interp o (fun i => eval SA ρ (args i))

/-- Term evaluation commutes with every algebra homomorphism. -/
theorem eval_hom {Sg : Signature} {V : Type x} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B} (h : AlgHom SA SB)
    (ρ : V → A) (t : Term Sg V) :
    h (eval SA ρ t) = eval SB (fun a => h (ρ a)) t := by
  induction t with
  | var a => rfl
  | app o args ih =>
      calc
        h (SA.interp o (fun i => eval SA ρ (args i))) =
            SB.interp o (fun i => h (eval SA ρ (args i))) :=
          h.map_op o (fun i => eval SA ρ (args i))
        _ = SB.interp o (fun i => eval SB (fun a => h (ρ a)) (args i)) := by
          apply congrArg (SB.interp o)
          funext i
          exact ih i

end Term

/-- An equation is a pair of terms in a common signature and variable type. -/
structure Equation (Sg : Signature) (V : Type x) where
  lhs : Term Sg V
  rhs : Term Sg V

/-- An equation holds when all assignments give equal evaluations. -/
def Equation.Holds {Sg : Signature} {V : Type x} {A : Type v}
    (SA : Alg Sg A) (e : Equation Sg V) : Prop :=
  ∀ ρ : V → A, Term.eval SA ρ e.lhs = Term.eval SA ρ e.rhs

/-- LDML-T5 semantic core: surjective homomorphic images preserve equations. -/
theorem equation_holds_of_surjective_hom
    {Sg : Signature} {V : Type x} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B}
    (h : AlgHom SA SB) (hsurj : Function.Surjective h)
    (e : Equation Sg V) :
    e.Holds SA → e.Holds SB := by
  intro hsource ρB
  let ρA : V → A := fun a => Classical.choose (hsurj (ρB a))
  have hρ : (fun a => h (ρA a)) = ρB := by
    funext a
    exact Classical.choose_spec (hsurj (ρB a))
  calc
    Term.eval SB ρB e.lhs = Term.eval SB (fun a => h (ρA a)) e.lhs := by
      rw [hρ]
    _ = h (Term.eval SA ρA e.lhs) := (Term.eval_hom h ρA e.lhs).symm
    _ = h (Term.eval SA ρA e.rhs) := congrArg h (hsource ρA)
    _ = Term.eval SB (fun a => h (ρA a)) e.rhs := Term.eval_hom h ρA e.rhs
    _ = Term.eval SB ρB e.rhs := by
      rw [hρ]

/-- Inclusion of any declared equation panel under a surjective homomorphism. -/
theorem equation_panel_monotone
    {Sg : Signature} {V : Type x} {A : Type v} {B : Type w}
    {SA : Alg Sg A} {SB : Alg Sg B}
    (h : AlgHom SA SB) (hsurj : Function.Surjective h)
    (panel : Equation Sg V → Prop) :
    (∀ e, panel e → e.Holds SA) →
      ∀ e, panel e → e.Holds SB := by
  intro hpanel e he
  exact equation_holds_of_surjective_hom h hsurj e (hpanel e he)

end LessMore.Algebra
