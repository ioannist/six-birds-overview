import SixBirdsSAU.Framework.RepresentationCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.GroupTheory.GroupAction.Defs

/-!
Six declared primitive heads and typed finite combinations of actual operations.
Labels classify the declared syntax, not extensionally equal functions. Every
node has a separate declaration check, and lower verifier acceptance is checked
on the actual verifier function. Evaluation and labels alone assert no SAU,
source recognition, reduction, canonical form or automatic saturation closure.
-/
noncomputable section
namespace SixBirdsSAU.Framework.BasicAuditGrammar
open scoped BigOperators

universe u

inductive Primitive (A : Type u) : Type u → Type (u + 1) where
  | power (State : Type u) (read : A ≃ (State → State)) (degree : ℕ)
      (bound : 2 ≤ degree) : Primitive A (State → State)
  | composite (State : Type u) (count : ℕ) (bound : 2 ≤ count)
      (updates : Fin count → A → State → State) : Primitive A (State → State)
  | coefficient (Raw B : Type u) (formed : A → Raw) (audit : Raw → B) : Primitive A B
  | projection (B : Type u) (shadow : A → B) : Primitive A B
  | invariant (G B : Type u) (group : Group G) (action : @MulAction G B group.toMonoid)
      (selected : A → B) : Primitive A B
  | orbitSum (B : Type u) (algebra : AddCommMonoid B) (count : ℕ)
      (orbit : Fin count → A → B) : Primitive A B
  | orbitProduct (B : Type u) (algebra : CommMonoid B) (count : ℕ)
      (orbit : Fin count → A → B) : Primitive A B
  | symmetric (B : Type u) (count : ℕ) (orbit : Fin count → A → B)
      (aggregate : (Fin count → B) → B)
      (symmetry : ∀ values (perm : Equiv.Perm (Fin count)),
        aggregate (values ∘ perm) = aggregate values) : Primitive A B
  | quotient (relation : Setoid A) : Primitive A (Quotient relation)

def Primitive.eval {A B : Type u} : Primitive A B → A → B
  | .power _ read degree _, input => (read input)^[degree]
  | .composite _ count _ updates, input =>
      (List.ofFn (fun i : Fin count => updates i input)).foldr
        (fun update accumulated => update ∘ accumulated) id
  | .coefficient _ _ formed audit, input => audit (formed input)
  | .projection _ shadow, input => shadow input
  | .invariant _ _ _ _ selected, input => selected input
  | .orbitSum _ algebra _ orbit, input =>
      letI := algebra
      ∑ i, orbit i input
  | .orbitProduct _ algebra _ orbit, input =>
      letI := algebra
      ∏ i, orbit i input
  | .symmetric _ _ orbit aggregate _, input => aggregate (fun i => orbit i input)
  | .quotient relation, input => Quotient.mk relation input

def Primitive.label {A B : Type u} : Primitive A B → ProfileLabel
  | .power .. | .composite .. => .RootComp
  | .coefficient .. => .Coeff
  | .projection .. => .ProjShad
  | .invariant .. => .InvDesc
  | .orbitSum .. | .orbitProduct .. | .symmetric .. => .AggInv
  | .quotient .. => .ObsLed

/-- Pointwise invariance is an actual action check, not a label consequence.
Other primitive constructor shapes need their original bridge audits separately. -/
def Primitive.shapeAudit {A B : Type u} : Primitive A B → A → Prop
  | .invariant G _ group action selected, input =>
      letI := group
      letI := action
      ∀ g : G, g • selected input = selected input
  | _, _ => True

def registry : List ProfileLabel := [.RootComp, .Coeff, .ProjShad, .InvDesc, .AggInv, .ObsLed]

def canonicalFour : List ProfileLabel := [.RootComp, .Coeff, .InvDesc, .ObsLed]

theorem registry_nodup : registry.Nodup := by decide

theorem canonical_four_nodup : canonicalFour.Nodup := by
  unfold canonicalFour
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.nodup_nil]
  decide

theorem every_label_registered (label : ProfileLabel) : label ∈ registry := by
  cases label <;> simp [registry]

theorem primitive_head_unique {A B : Type u} (head : Primitive A B) :
    ∃! label : ProfileLabel, label ∈ registry ∧ head.label = label := by
  refine ⟨head.label, ⟨every_label_registered _, rfl⟩, ?_⟩
  intro other matched
  exact matched.2.symm

inductive Term (A : Type u) : Type u → Type (u + 1) where
  | primitive {B : Type u} (head : Primitive A B) : Term A B
  | pair {B C : Type u} (left : Term A B) (right : Term A C) : Term A (B × C)
  | sum {B : Type u} (algebra : AddMonoid B) (left right : Term A B) : Term A B
  | product {B : Type u} (algebra : Monoid B) (left right : Term A B) : Term A B
  | tuple {B : Type u} (count : ℕ) (components : Fin count → Term A B) : Term A (Fin count → B)
  | conjunction (left right : Term A (ULift.{u} Prop)) : Term A (ULift.{u} Prop)
  | all (count : ℕ) (components : Fin count → Term A (ULift.{u} Prop)) : Term A (ULift.{u} Prop)
  | verify {B C : Type u} (verifier : B → C) (argument : Term A B) : Term A C

def Term.eval {A : Type u} : {B : Type u} → Term A B → A → B
  | _, .primitive head, input => head.eval input
  | _, .pair left right, input => (left.eval input, right.eval input)
  | _, .sum algebra left right, input =>
      letI := algebra
      left.eval input + right.eval input
  | _, .product algebra left right, input =>
      letI := algebra
      left.eval input * right.eval input
  | _, .tuple _ components, input => fun i => (components i).eval input
  | _, .conjunction left right, input => ⟨(left.eval input).down ∧ (right.eval input).down⟩
  | _, .all _ components, input => ⟨∀ i, ((components i).eval input).down⟩
  | _, .verify verifier argument, input => verifier (argument.eval input)

/-- Ordered traversal retains repeated heads. It performs no reduction. -/
def Term.labels {A : Type u} : {B : Type u} → Term A B → List ProfileLabel
  | _, .primitive head => [head.label]
  | _, .pair left right => left.labels ++ right.labels
  | _, .sum _ left right => left.labels ++ right.labels
  | _, .product _ left right => left.labels ++ right.labels
  | _, .tuple _ components => (List.ofFn (fun i => (components i).labels)).flatten
  | _, .conjunction left right => left.labels ++ right.labels
  | _, .all _ components => (List.ofFn (fun i => (components i).labels)).flatten
  | _, .verify _ argument => argument.labels

def Term.primitiveHead {A : Type u} : {B : Type u} → Term A B → Option ProfileLabel
  | _, .primitive head => some head.label
  | _, _ => none

inductive Subterm {A : Type u} : {B C : Type u} → Term A B → Term A C → Prop where
  | reflexive (term : Term A B) : Subterm term term
  | pairLeft {child : Term A B} {left : Term A C} {right : Term A E}
      (occurs : Subterm child left) : Subterm child (.pair left right)
  | pairRight {child : Term A B} {left : Term A C} {right : Term A E}
      (occurs : Subterm child right) : Subterm child (.pair left right)
  | sumLeft (algebra : AddMonoid C) {child : Term A B} {left right : Term A C}
      (occurs : Subterm child left) : Subterm child (.sum algebra left right)
  | sumRight (algebra : AddMonoid C) {child : Term A B} {left right : Term A C}
      (occurs : Subterm child right) : Subterm child (.sum algebra left right)
  | productLeft (algebra : Monoid C) {child : Term A B} {left right : Term A C}
      (occurs : Subterm child left) : Subterm child (.product algebra left right)
  | productRight (algebra : Monoid C) {child : Term A B} {left right : Term A C}
      (occurs : Subterm child right) : Subterm child (.product algebra left right)
  | tuple {child : Term A B} {count : ℕ} {components : Fin count → Term A C}
      (i : Fin count) (occurs : Subterm child (components i)) : Subterm child (.tuple count components)
  | conjunctionLeft {child : Term A B} {left right : Term A (ULift.{u} Prop)}
      (occurs : Subterm child left) : Subterm child (.conjunction left right)
  | conjunctionRight {child : Term A B} {left right : Term A (ULift.{u} Prop)}
      (occurs : Subterm child right) : Subterm child (.conjunction left right)
  | all {child : Term A B} {count : ℕ} {components : Fin count → Term A (ULift.{u} Prop)}
      (i : Fin count) (occurs : Subterm child (components i)) : Subterm child (.all count components)
  | verify {child : Term A B} {argument : Term A C} (verifier : C → E)
      (occurs : Subterm child argument) : Subterm child (.verify verifier argument)

/-- Every reported label has an actual typed primitive occurrence in the term. -/
theorem label_has_primitive {A B : Type u} (term : Term A B) :
    ∀ label ∈ term.labels, ∃ (C : Type u) (head : Primitive A C),
      Subterm (.primitive head) term ∧ head.label = label := by
  induction term with
  | primitive head =>
    intro label member
    have equal : label = head.label := List.mem_singleton.mp member
    exact ⟨_, head, .reflexive _, equal.symm⟩
  | pair left right hl hr =>
    intro label member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨C, head, occurs, equal⟩ := hl label member
      exact ⟨C, head, .pairLeft occurs, equal⟩
    · obtain ⟨C, head, occurs, equal⟩ := hr label member
      exact ⟨C, head, .pairRight occurs, equal⟩
  | sum algebra left right hl hr =>
    intro label member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨C, head, occurs, equal⟩ := hl label member
      exact ⟨C, head, .sumLeft algebra occurs, equal⟩
    · obtain ⟨C, head, occurs, equal⟩ := hr label member
      exact ⟨C, head, .sumRight algebra occurs, equal⟩
  | product algebra left right hl hr =>
    intro label member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨C, head, occurs, equal⟩ := hl label member
      exact ⟨C, head, .productLeft algebra occurs, equal⟩
    · obtain ⟨C, head, occurs, equal⟩ := hr label member
      exact ⟨C, head, .productRight algebra occurs, equal⟩
  | tuple count components ih =>
    intro label member
    obtain ⟨labels, inLists, member⟩ := List.mem_flatten.mp member
    obtain ⟨i, equal⟩ := List.mem_ofFn.mp inLists
    rw [← equal] at member
    obtain ⟨C, head, occurs, equal⟩ := ih i label member
    exact ⟨C, head, .tuple i occurs, equal⟩
  | conjunction left right hl hr =>
    intro label member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨C, head, occurs, equal⟩ := hl label member
      exact ⟨C, head, .conjunctionLeft occurs, equal⟩
    · obtain ⟨C, head, occurs, equal⟩ := hr label member
      exact ⟨C, head, .conjunctionRight occurs, equal⟩
  | all count components ih =>
    intro label member
    obtain ⟨labels, inLists, member⟩ := List.mem_flatten.mp member
    obtain ⟨i, equal⟩ := List.mem_ofFn.mp inLists
    rw [← equal] at member
    obtain ⟨C, head, occurs, equal⟩ := ih i label member
    exact ⟨C, head, .all i occurs, equal⟩
  | verify verifier argument ih =>
    intro label member
    obtain ⟨C, head, occurs, equal⟩ := ih label member
    exact ⟨C, head, .verify verifier occurs, equal⟩

/-- Declaration and verifier checks are tied to the actual typed nodes/maps.
Identifying these checks with an original source instrument is applicability. -/
structure Declaration (A : Type u) where
  recorded : {B : Type u} → Term A B → Prop
  verifierAccepted : {B C : Type u} → (B → C) → Prop

def Term.Audits {A : Type u} (D : Declaration A) : {B : Type u} → Term A B → A → Prop
  | _, term@(.primitive head), input => D.recorded term ∧ head.shapeAudit input
  | _, term@(.pair left right), input => D.recorded term ∧ left.Audits D input ∧ right.Audits D input
  | _, term@(.sum _ left right), input => D.recorded term ∧ left.Audits D input ∧ right.Audits D input
  | _, term@(.product _ left right), input => D.recorded term ∧ left.Audits D input ∧ right.Audits D input
  | _, term@(.tuple _ components), input => D.recorded term ∧ ∀ i, (components i).Audits D input
  | _, term@(.conjunction left right), input => D.recorded term ∧ left.Audits D input ∧ right.Audits D input
  | _, term@(.all _ components), input => D.recorded term ∧ ∀ i, (components i).Audits D input
  | _, term@(.verify verifier argument), input =>
      D.recorded term ∧ D.verifierAccepted verifier ∧ argument.Audits D input

theorem subterm_audits {A B C : Type u} {D : Declaration A} {input : A}
    {child : Term A B} {parent : Term A C} (occurs : Subterm child parent)
    (checked : parent.Audits D input) : child.Audits D input := by
  induction occurs with
  | reflexive => exact checked
  | pairLeft _ ih | sumLeft _ _ ih | productLeft _ _ ih | conjunctionLeft _ ih =>
    exact ih checked.2.1
  | pairRight _ ih | sumRight _ _ ih | productRight _ _ ih | conjunctionRight _ ih =>
    exact ih checked.2.2
  | tuple i _ ih | all i _ ih => exact ih (checked.2 i)
  | verify _ _ ih => exact ih checked.2.2

theorem every_label_has_checked_primitive {A B : Type u} (D : Declaration A) (term : Term A B)
    (input : A) (checked : term.Audits D input) (label : ProfileLabel) (member : label ∈ term.labels) :
    ∃ (C : Type u) (head : Primitive A C), head.label = label ∧
      D.recorded (.primitive head) ∧ head.shapeAudit input := by
  obtain ⟨C, head, occurs, equal⟩ := label_has_primitive term label member
  have leaf := subterm_audits occurs checked
  exact ⟨C, head, equal, leaf.1, leaf.2⟩

theorem all_labels_registered {A B : Type u} (term : Term A B) :
    ∀ label ∈ term.labels, label ∈ registry := by
  intro label member
  obtain ⟨_, head, _, equal⟩ := label_has_primitive term label member
  rw [← equal]
  exact every_label_registered head.label

/-- The finite list is constructed from the term, not supplied as a conclusion. -/
theorem finite_composite_classification {A B : Type u} (term : Term A B) :
    ∃ labels : List ProfileLabel, labels = term.labels ∧ ∀ label ∈ labels, label ∈ registry := by
  exact ⟨term.labels, rfl, all_labels_registered term⟩

theorem primitive_profile_list {A B : Type u} (head : Primitive A B) :
    (Term.primitive head).labels = [head.label] ∧
    (Term.primitive head).primitiveHead = some head.label := ⟨rfl, rfl⟩

theorem audits_record_actual_node {A B : Type u} (D : Declaration A) (term : Term A B) (input : A)
    (checked : term.Audits D input) : D.recorded term := by
  cases term <;> exact checked.1

theorem pair_audits_components {A B C : Type u} {D : Declaration A}
    {left : Term A B} {right : Term A C} {input : A}
    (checked : (Term.pair left right).Audits D input) :
    left.Audits D input ∧ right.Audits D input := checked.2

theorem sum_audits_components {A B : Type u} (algebra : AddMonoid B) {D : Declaration A}
    {left right : Term A B} {input : A} (checked : (Term.sum algebra left right).Audits D input) :
    left.Audits D input ∧ right.Audits D input := checked.2

theorem verifier_acceptance_required {A B C : Type u} {D : Declaration A}
    {verifier : B → C} {argument : Term A B} {input : A}
    (checked : (Term.verify verifier argument).Audits D input) : D.verifierAccepted verifier := checked.2.1

section Binding
variable {P : LowerProblemProfile} {p : P.Problem} (B : RepresentationContext P p)
  (A C : Type u)

structure Binding where
  program : Term A C
  inputRead : B.Structure ≃ A
  expressionRead : B.Expression ≃ C
  expressionLaw : ∀ U, expressionRead (B.expression U) = program.eval (inputRead U)
  declaration : Declaration A

variable {B A C}

def Binding.AuditedAt (D : Binding B A C) (U : B.Structure) (answer : Ans0 P p) : Prop :=
  D.program.Audits D.declaration (D.inputRead U) ∧ B.AuditedReturn U answer

/-- The certificate concerns the unchanged original problem and every original
candidate. Reduction of a source trace is a further applicability obligation. -/
def Binding.CertifiedAt (D : Binding B A C) (U : B.Structure) (answer : Ans0 P p) : Prop :=
  D.program.Audits D.declaration (D.inputRead U) ∧ RepresentationSAU B U answer

theorem certified_is_audited (D : Binding B A C) (U : B.Structure) (answer : Ans0 P p)
    (checked : D.CertifiedAt U answer) : D.AuditedAt U answer := by
  obtain ⟨W⟩ := checked.2
  exact ⟨checked.1, W.auditedDescent⟩

theorem bound_expression_exact (D : Binding B A C) (U : B.Structure) :
    D.expressionRead.symm (D.program.eval (D.inputRead U)) = B.expression U := by
  rw [← D.expressionLaw, Equiv.symm_apply_apply]

theorem bound_classification (D : Binding B A C) (U : B.Structure) (answer : Ans0 P p)
    (checked : D.AuditedAt U answer) :
    D.declaration.recorded D.program ∧
    D.expressionRead.symm (D.program.eval (D.inputRead U)) = B.expression U ∧
    B.AuditedReturn U answer ∧ ∀ label ∈ D.program.labels, label ∈ registry :=
  ⟨audits_record_actual_node _ _ _ checked.1, bound_expression_exact D U,
    checked.2, all_labels_registered D.program⟩

end Binding
end SixBirdsSAU.Framework.BasicAuditGrammar
end
