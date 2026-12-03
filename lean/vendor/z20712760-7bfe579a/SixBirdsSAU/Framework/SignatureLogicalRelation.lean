import SixBirdsSAU.Framework.SignatureSyntax

/-! Typed interpretation transport, including functions and products.
The primitive compatibility law is explicit. No audit or trace claim follows
from type correctness without its separate mathematical premises. -/
namespace SixBirdsSAU.Framework.SignatureSyntax

variable {Sig : Signature} {I : Interpretation.{u} Sig} {J : Interpretation.{v} Sig}

def Related (atoms : (sort : Fin Sig.sortCount) → I.carriers sort → J.carriers sort → Prop) :
    (ty : Ty Sig.sortCount) → ty.denote I.carriers → ty.denote J.carriers → Prop
  | .atom sort => atoms sort
  | .arrow domain range => fun f g =>
      ∀ x y, Related atoms domain x y → Related atoms range (f x) (g y)
  | .product left right => fun x y =>
      Related atoms left x.1 y.1 ∧ Related atoms right x.2 y.2

def RelatedEnvironment
    (atoms : (sort : Fin Sig.sortCount) → I.carriers sort → J.carriers sort → Prop)
    {Γ : List (Ty Sig.sortCount)} (left : Environment I Γ) (right : Environment J Γ) : Prop :=
  ∀ ty index, Related atoms ty (left ty index) (right ty index)

theorem RelatedEnvironment.extend
    (atoms : (sort : Fin Sig.sortCount) → I.carriers sort → J.carriers sort → Prop)
    {Γ : List (Ty Sig.sortCount)} {ty : Ty Sig.sortCount}
    {left : Environment I Γ} {right : Environment J Γ}
    (environments : RelatedEnvironment atoms left right)
    {x : ty.denote I.carriers} {y : ty.denote J.carriers}
    (values : Related atoms ty x y) :
    RelatedEnvironment atoms (left.extend x) (right.extend y) := by
  intro ty index
  cases index with
  | here => exact values
  | there index => exact environments _ index

/-- Compatibility of actual primitive meanings transports every typed term,
including bound-variable application. This is not syntactic source recognition. -/
theorem Term.eval_related
    (atoms : (sort : Fin Sig.sortCount) → I.carriers sort → J.carriers sort → Prop)
    (primitives : ∀ primitive, Related atoms (Sig.primitiveType primitive)
      (I.primitives primitive) (J.primitives primitive))
    {Γ : List (Ty Sig.sortCount)} {ty : Ty Sig.sortCount} (term : Term Sig Γ ty)
    (left : Environment I Γ) (right : Environment J Γ)
    (environments : RelatedEnvironment atoms left right) :
    Related atoms ty (term.eval I left) (term.eval J right) := by
  induction term with
  | «variable» index => exact environments _ index
  | primitive primitive => exact primitives primitive
  | apply f x hf hx => exact (hf left right environments) _ _ (hx left right environments)
  | lambda body ih =>
    intro x y values
    exact ih _ _ (environments.extend atoms values)
  | pair x y hx hy => exact ⟨hx left right environments, hy left right environments⟩
  | first p hp => exact (hp left right environments).1
  | second p hp => exact (hp left right environments).2

end SixBirdsSAU.Framework.SignatureSyntax
