import ReceiptGeneration.Bootstrap

/-! Phase 1: independently supplied mathematical data; no bird enumeration. -/
namespace ReceiptGeneration
universe u v w

/-- Token identities retain distinct sources even for extensionally equal rules.
Logical premises are the image of this finite list; order/repetition are a
chosen proof presentation, not extra logical assumptions. -/
structure RuleGrammar (U : Type u) where
  Token : Type u
  inputs : Token → List U
  output : Token → U
  allowed : Token → Prop
  origin : Token → SourceRef

structure Doctrine (U : Type u) (A : Type w) where
  grammar : RuleGrammar U
  native : U → Prop
  provision : A → U → Prop
  generatorAllowed : A → Prop
  seedOrigin : U → SourceRef
  generatorOrigin : A → SourceRef
  languageId : Nat
  grammarVersion : Nat
  interventionScope : List Nat
  sourceRegime : List SourceRef

def Doctrine.initial {U : Type u} {A : Type w} (D : Doctrine U A)
    (B : A → Prop) (x : U) : Prop :=
  D.native x ∨ ∃ a, B a ∧ D.generatorAllowed a ∧ D.provision a x

/-- A stored object retains the actual doctrine as its dependent index. -/
structure Scoped {U : Type u} {A : Type w} (D : Doctrine U A) (β : Type v) where
  value : β

def Scoped.doctrine {U : Type u} {A : Type w} {D : Doctrine U A}
    {β : Type v} (_ : Scoped D β) : Doctrine U A := D

theorem RG_T0_scope {U : Type u} {A : Type w} {D : Doctrine U A}
    {β : Type v} (x : Scoped D β) : x.doctrine = D := rfl

/-- Proof-carrying grammar changes, not ID-only casts, will be constructed later. -/
def InitialMonotone {U : Type u} {A : Type w} (D : Doctrine U A)
    {B C : A → Prop} (h : ∀ a, B a → C a) :
    ∀ x, D.initial B x → D.initial C x := by
  intro x hx
  rcases hx with hn | ⟨a, hb, ha, hp⟩
  · exact Or.inl hn
  · exact Or.inr ⟨a, h a hb, ha, hp⟩

end ReceiptGeneration
