import ReceiptGeneration.Formation
import ReceiptGeneration.Receipts.Core

namespace ReceiptGeneration.Witnesses
universe u v
variable {U : Type u} {A : Type v}

/-- Actual alternative seed/provision evidence is Type-valued. -/
inductive Admission (D : Doctrine U A) (B : A → Prop) : U → Type (max u v) where
  | native (x : U) (given : D.native x) : Admission D B x
  | provided (a : A) (selected : B a) (allowed : D.generatorAllowed a)
      (x : U) (provides : D.provision a x) : Admission D B x

def Admission.sound {D : Doctrine U A} {B : A → Prop} :
    {x : U} → Admission D B x → D.initial B x
  | _, .native _ h => Or.inl h
  | _, .provided a hb ha _ hx => Or.inr ⟨a,hb,ha,hx⟩

def Admission.source {D : Doctrine U A} {B : A → Prop} :
    {x : U} → Admission D B x → SourceRef
  | x, .native _ _ => D.seedOrigin x
  | _, .provided a _ _ _ _ => D.generatorOrigin a

theorem admission_complete (D : Doctrine U A) (B : A → Prop) (x : U) :
    D.initial B x ↔ Nonempty (Admission D B x) := by
  constructor
  · rintro (h | ⟨a,hb,ha,hx⟩)
    · exact ⟨.native x h⟩
    · exact ⟨.provided a hb ha x hx⟩
  · rintro ⟨h⟩
    exact h.sound

inductive Tree (D : Doctrine U A) (B : A → Prop) : U → Type (max u v) where
  | seed {x : U} (a : Admission D B x) : Tree D B x
  | node (r : D.grammar.Token) (h : D.grammar.allowed r)
      (children : (i : Fin (D.grammar.inputs r).length) →
        Tree D B ((D.grammar.inputs r).get i)) : Tree D B (D.grammar.output r)

def Tree.erase {D : Doctrine U A} {B : A → Prop} :
    {x : U} → Tree D B x → Derivation D.grammar (D.initial B) x
  | _, .seed a => .seed _ a.sound
  | _, .node r h ds => .rule r h (fun i => (ds i).erase)

theorem tree_complete (D : Doctrine U A) (B : A → Prop) (x : U) :
    Nonempty (Tree D B x) ↔ Closure D.grammar (D.initial B) x := by
  classical
  constructor
  · rintro ⟨t⟩
    exact (closure_iff_derivable _ _ _).mpr ⟨t.erase⟩
  · intro hx
    obtain ⟨d⟩ := (closure_iff_derivable _ _ _).mp hx
    induction d with
    | seed x h =>
        obtain ⟨a⟩ := (admission_complete D B x).mp h
        exact ⟨Tree.seed a⟩
    | rule r h ds ih =>
        exact ⟨Tree.node r h (fun i => Classical.choice
          (ih i ((closure_iff_derivable _ _ _).mpr ⟨ds i⟩)))⟩

/-- A body has a real derivation under the exact doctrine and selected providers. -/
structure FormedRecord (D : Doctrine U A) (B : A → Prop) where
  record : U
  derivation : Tree D B record

theorem scope_bound_generated {D : Doctrine U A} {B : A → Prop}
    (r : FormedRecord D B) : Closure D.grammar (D.initial B) r.record :=
  (tree_complete D B r.record).mp ⟨r.derivation⟩

/-- Ordered node history. Admission.source depends on the actual admitted
provider witness, so alternative suppliers are not proof-irrelevance erased. -/
def Tree.events {D : Doctrine U A} {B : A → Prop}
    (P : Receipts.Policy D.grammar) (path : List Nat) :
    {x : U} → Tree D B x → List (Receipts.Event D.grammar)
  | x, .seed a => [⟨x,none,[],a.source,[]⟩]
  | _, .node r _ ds => (P.uses r path).flatMap
      (fun i => (ds i).events P (path ++ [i.val])) ++ [Receipts.ruleEvent P r]

structure Lifted (D : Doctrine U A) (B : A → Prop)
    (P : Receipts.Policy D.grammar) (H : List (Receipts.Event D.grammar)) (x : U) where
  tree : Tree D B x
  history : List (Receipts.Event D.grammar)
  bound : history = H ++ tree.events P []

def lift {D : Doctrine U A} {B : A → Prop} (P : Receipts.Policy D.grammar)
    (H : List (Receipts.Event D.grammar)) {x : U} (d : Tree D B x) : Lifted D B P H x :=
  ⟨d,H ++ d.events P [],rfl⟩

theorem erase_lift {D : Doctrine U A} {B : A → Prop} (P : Receipts.Policy D.grammar)
    (H : List (Receipts.Event D.grammar)) {x : U} (d : Tree D B x) :
    (lift P H d).tree = d := rfl

theorem source_of_supplied_leaf {D : Doctrine U A} {B : A → Prop}
    (P : Receipts.Policy D.grammar) {x : U} (a : Admission D B x) :
    (Tree.seed a).events P [] = [⟨x,none,[],a.source,[]⟩] := rfl

end ReceiptGeneration.Witnesses
