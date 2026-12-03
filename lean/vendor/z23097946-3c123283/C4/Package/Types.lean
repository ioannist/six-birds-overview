import Mathlib
/-! A package declaration is distinct from a state running under that declaration.
Option none denotes no admitted call, while an admitted fault retains effects. -/
namespace C4
universe u v w
structure Effect (S : Type u) (O : Type v) where
  next : S
  output : Option O
  fault : Option Nat
  work : Nat
  sources : List Nat
  deriving DecidableEq

structure Contract (S : Type u) (A : Type v) (E : Type w) where
  assume : S → A → Prop
  guarantee : S → A → E → Prop

structure Package where
  State : Type
  Input : Type
  Output : Type
  Grammar : Type
  parameter : Type
  installed : Grammar
  settings : parameter
  legal : Grammar → Prop
  scope : State → Prop
  «public» : State → List Nat
  execute : Grammar → parameter → State → Input → Option (Effect State Output)

/-- Updating settings in this structure does not manufacture a new grammar. -/
def Package.retune (p : Package) (v : p.parameter) : Package := {p with settings := v}

theorem C4_T1_retuning_fixed_grammar (p : Package) (v : p.parameter) :
    (p.retune v).Grammar = p.Grammar := rfl

theorem C4_T1_retuning_fixed_interpreter (p : Package) (v : p.parameter) :
    (p.retune v).execute = p.execute := rfl

def Fulfills {S A E : Type} (step : S → A → E → Prop) (c : Contract S A E) : Prop :=
  ∀ s a, c.assume s a → ∀ e, step s a e → c.guarantee s a e
end C4
