import SixBirdsSAU.Framework.SignatureSyntax

/-! Structural trees of actual typed terms. Trees retain binder positions
and primitive indices; typing still belongs to the original term. -/
namespace SixBirdsSAU.Framework.SignatureSyntax

def Variable.position {n : Nat} {Γ : List (Ty n)} {ty : Ty n} : Variable Γ ty → Nat
  | .here => 0
  | .there index => index.position + 1

inductive Tree where
  | bound (position : Nat)
  | symbol (index : Nat)
  | application (function argument : Tree)
  | lambda (body : Tree)
  | pair (left right : Tree)
  | first (pair : Tree)
  | second (pair : Tree)
  deriving DecidableEq, Repr

def Term.tree {Sig : Signature} : {Γ : List (Ty Sig.sortCount)} → {ty : Ty Sig.sortCount} →
    Term Sig Γ ty → Tree
  | _, _, .variable index => .bound index.position
  | _, _, .primitive index => .symbol index.val
  | _, _, .apply f x => .application f.tree x.tree
  | _, _, .lambda body => .lambda body.tree
  | _, _, .pair x y => .pair x.tree y.tree
  | _, _, .first p => .first p.tree
  | _, _, .second p => .second p.tree

end SixBirdsSAU.Framework.SignatureSyntax
