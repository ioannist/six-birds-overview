import SixBirdsSAU.Framework.BasicAuditGrammar
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Reduction inside an actual finite typed boundary expression. The declared role
policy tests computed material and the same answer; it does not supply a profile
classification. Minimality is among audited subexpressions satisfying that fixed
policy, including subexpressions of different output types. Identifying the
policy/readers with a source proof role, or contracting a general source trace,
requires separate applicability. Selection here is mathematical existence.
-/
noncomputable section
namespace SixBirdsSAU.Framework.BasicAuditReduction
open BasicAuditGrammar
open scoped BigOperators
universe u v

def nodeCount {A : Type u} : {C : Type u} → Term A C → ℕ
  | _, .primitive _ => 1
  | _, .pair left right => 1 + nodeCount left + nodeCount right
  | _, .sum _ left right => 1 + nodeCount left + nodeCount right
  | _, .product _ left right => 1 + nodeCount left + nodeCount right
  | _, .tuple _ components => 1 + ∑ i, nodeCount (components i)
  | _, .conjunction left right => 1 + nodeCount left + nodeCount right
  | _, .all _ components => 1 + ∑ i, nodeCount (components i)
  | _, .verify _ argument => 1 + nodeCount argument

def nodes {A : Type u} : {C : Type u} → Term A C → List (Σ E : Type u, Term A E)
  | _, .primitive head => [⟨_, .primitive head⟩]
  | _, .pair left right => ⟨_, .pair left right⟩ :: (nodes left ++ nodes right)
  | _, .sum algebra left right => ⟨_, .sum algebra left right⟩ :: (nodes left ++ nodes right)
  | _, .product algebra left right => ⟨_, .product algebra left right⟩ :: (nodes left ++ nodes right)
  | _, .tuple count components => ⟨_, .tuple count components⟩ :: (List.ofFn (fun i => nodes (components i))).flatten
  | _, .conjunction left right => ⟨_, .conjunction left right⟩ :: (nodes left ++ nodes right)
  | _, .all count components => ⟨_, .all count components⟩ :: (List.ofFn (fun i => nodes (components i))).flatten
  | _, .verify verifier argument => ⟨_, .verify verifier argument⟩ :: nodes argument

theorem self_mem_nodes {A C : Type u} (term : Term A C) : ⟨C, term⟩ ∈ nodes term := by
  cases term <;> simp [nodes]

theorem subterm_mem_nodes {A C E : Type u} {child : Term A C} {parent : Term A E}
    (occurs : Subterm child parent) : ⟨C, child⟩ ∈ nodes parent := by
  induction occurs with
  | reflexive => exact self_mem_nodes _
  | pairLeft _ ih | sumLeft _ _ ih | productLeft _ _ ih | conjunctionLeft _ ih =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
  | pairRight _ ih | sumRight _ _ ih | productRight _ _ ih | conjunctionRight _ ih =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
  | tuple i _ ih | all i _ ih =>
    apply List.mem_cons_of_mem
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ih⟩
  | verify _ _ ih => exact List.mem_cons_of_mem _ ih

theorem node_count_positive {A C : Type u} (term : Term A C) : 0 < nodeCount term := by
  cases term <;> simp only [nodeCount] <;> omega

theorem subterm_trans {A C E F : Type u} {child : Term A C} {middle : Term A E}
    {parent : Term A F} (first : Subterm child middle) (second : Subterm middle parent) :
    Subterm child parent := by
  induction second with
  | reflexive => exact first
  | pairLeft _ ih => exact .pairLeft (ih first)
  | pairRight _ ih => exact .pairRight (ih first)
  | sumLeft algebra _ ih => exact .sumLeft algebra (ih first)
  | sumRight algebra _ ih => exact .sumRight algebra (ih first)
  | productLeft algebra _ ih => exact .productLeft algebra (ih first)
  | productRight algebra _ ih => exact .productRight algebra (ih first)
  | tuple i _ ih => exact .tuple i (ih first)
  | conjunctionLeft _ ih => exact .conjunctionLeft (ih first)
  | conjunctionRight _ ih => exact .conjunctionRight (ih first)
  | all i _ ih => exact .all i (ih first)
  | verify verifier _ ih => exact .verify verifier (ih first)

theorem subterm_node_count_le {A C E : Type u} {child : Term A C} {parent : Term A E}
    (occurs : Subterm child parent) : nodeCount child ≤ nodeCount parent := by
  induction occurs with
  | reflexive => exact le_rfl
  | pairLeft _ ih | pairRight _ ih | sumLeft _ _ ih | sumRight _ _ ih
    | productLeft _ _ ih | productRight _ _ ih | conjunctionLeft _ ih
    | conjunctionRight _ ih | verify _ _ ih => simp only [nodeCount]; omega
  | @tuple B C child count components i _ ih =>
    have bound : nodeCount (components i) ≤ ∑ j, nodeCount (components j) :=
      Finset.single_le_sum (f := fun j => nodeCount (components j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [nodeCount]
    omega
  | @all B child count components i _ ih =>
    have bound : nodeCount (components i) ≤ ∑ j, nodeCount (components j) :=
      Finset.single_le_sum (f := fun j => nodeCount (components j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [nodeCount]
    omega

theorem subterm_equal_or_smaller {A C E : Type u} {child : Term A C} {parent : Term A E}
    (occurs : Subterm child parent) : HEq child parent ∨ nodeCount child < nodeCount parent := by
  induction occurs with
  | reflexive => exact Or.inl HEq.rfl
  | pairLeft inside _ | pairRight inside _ | sumLeft _ inside _ | sumRight _ inside _
    | productLeft _ inside _ | productRight _ inside _ | conjunctionLeft inside _
    | conjunctionRight inside _ | verify _ inside _ =>
    right
    have bound := subterm_node_count_le inside
    simp only [nodeCount]
    omega
  | @tuple B C child count components i inside _ =>
    right
    have bound := subterm_node_count_le inside
    have sumBound : nodeCount (components i) ≤ ∑ j, nodeCount (components j) :=
      Finset.single_le_sum (f := fun j => nodeCount (components j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [nodeCount]
    omega
  | @all B child count components i inside _ =>
    right
    have bound := subterm_node_count_le inside
    have sumBound : nodeCount (components i) ≤ ∑ j, nodeCount (components j) :=
      Finset.single_le_sum (f := fun j => nodeCount (components j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [nodeCount]
    omega

structure RolePolicy (A : Type u) (Answer : Type v) where
  accepts : {C : Type u} → Term A C → C → Answer → Prop

def RoleAt {A C : Type u} {Answer : Type v} (R : RolePolicy A Answer)
    (term : Term A C) (input : A) (answer : Answer) : Prop :=
  R.accepts term (term.eval input) answer

def Reduced {A C : Type u} {Answer : Type v} (D : Declaration A)
    (R : RolePolicy A Answer) (term : Term A C) (input : A) (answer : Answer) : Prop :=
  term.Audits D input ∧ RoleAt R term input answer ∧
    ∀ {E : Type u} (child : Term A E), Subterm child term →
      nodeCount child < nodeCount term → ¬ (child.Audits D input ∧ RoleAt R child input answer)

theorem reduced_excludes_every_proper_subterm {A C E : Type u} {Answer : Type v}
    {D : Declaration A} {R : RolePolicy A Answer} {term : Term A C}
    {input : A} {answer : Answer} (reduced : Reduced D R term input answer)
    (child : Term A E) (occurs : Subterm child term) (proper : ¬ HEq child term) :
    ¬ (child.Audits D input ∧ RoleAt R child input answer) := by
  have smaller := (subterm_equal_or_smaller occurs).resolve_left proper
  exact reduced.2.2 child occurs smaller

theorem primitive_is_reduced {A C : Type u} {Answer : Type v} (D : Declaration A)
    (R : RolePolicy A Answer) (head : Primitive A C) (input : A) (answer : Answer)
    (checked : (Term.primitive head).Audits D input)
    (returned : RoleAt R (.primitive head) input answer) :
    Reduced D R (.primitive head) input answer := by
  refine ⟨checked, returned, ?_⟩
  intro E child occurs smaller
  cases occurs
  exact (Nat.lt_irrefl _ smaller).elim

/-- Heterogeneous subterms compete on the same declared answer and role.
No replacement certificate or classification is an input to this selection. -/
theorem exists_reduced_subterm {A C : Type u} {Answer : Type v} (D : Declaration A)
    (R : RolePolicy A Answer) (original : Term A C) (input : A) (answer : Answer)
    (checked : original.Audits D input) (returned : RoleAt R original input answer) :
    ∃ (E : Type u) (selected : Term A E), Subterm selected original ∧
      Reduced D R selected input answer ∧
      ∀ (F : Type u) (other : Term A F), Subterm other original →
        other.Audits D input → RoleAt R other input answer → nodeCount selected ≤ nodeCount other := by
  classical
  let eligible : ℕ → Prop := fun n => ∃ (E : Type u) (term : Term A E),
    Subterm term original ∧ term.Audits D input ∧ RoleAt R term input answer ∧ nodeCount term = n
  have inhabited : ∃ n, eligible n :=
    ⟨nodeCount original, _, original, .reflexive _, checked, returned, rfl⟩
  obtain ⟨E, selected, occurs, audited, sameRole, size⟩ := Nat.find_spec inhabited
  have least (F : Type u) (other : Term A F) (inOriginal : Subterm other original)
      (checkedOther : other.Audits D input) (sameOther : RoleAt R other input answer) :
      nodeCount selected ≤ nodeCount other := by
    rw [size]
    exact Nat.find_min' inhabited ⟨F, other, inOriginal, checkedOther, sameOther, rfl⟩
  refine ⟨E, selected, occurs, ⟨audited, sameRole, ?_⟩, least⟩
  intro F child inSelected smaller accepted
  have bound := least F child (subterm_trans inSelected occurs) accepted.1 accepted.2
  omega

theorem reduced_classification {A C : Type u} {Answer : Type v} (D : Declaration A)
    (R : RolePolicy A Answer) (term : Term A C) (input : A) (answer : Answer)
    (reduced : Reduced D R term input answer) :
    D.recorded term ∧ RoleAt R term input answer ∧
      ∀ label ∈ term.labels, label ∈ registry ∧
        ∃ (E : Type u) (head : Primitive A E), Subterm (.primitive head) term ∧
          head.label = label ∧ D.recorded (.primitive head) ∧ head.shapeAudit input := by
  refine ⟨audits_record_actual_node _ _ _ reduced.1, reduced.2.1, ?_⟩
  intro label member
  obtain ⟨E, head, occurs, equal⟩ := label_has_primitive term label member
  have checked := subterm_audits occurs reduced.1
  exact ⟨all_labels_registered term label member, E, head, occurs, equal, checked⟩

theorem reduced_primitive_classification {A C : Type u} {Answer : Type v}
    (D : Declaration A) (R : RolePolicy A Answer) (term : Term A C)
    (input : A) (answer : Answer) (reduced : Reduced D R term input answer)
    (primitive : ∃ label, term.primitiveHead = some label) :
    D.recorded term ∧ ∃! label, term.primitiveHead = some label ∧ label ∈ registry := by
  refine ⟨audits_record_actual_node _ _ _ reduced.1, ?_⟩
  obtain ⟨label, matching⟩ := primitive
  refine ⟨label, ⟨matching, every_label_registered _⟩, ?_⟩
  intro other claimed
  exact Option.some.inj (claimed.1.symm.trans matching)

/-- Actual computed values must match after a genuine output-type equality. -/
def valuePolicy (A B : Type u) : RolePolicy A B where
  accepts := fun {C} _ value answer => ∃ h : C = B, cast h value = answer

/-- Whole-family agreement is a different policy from agreement at one input. -/
def familyPolicy (A B : Type u) : RolePolicy A (A → B) where
  accepts := fun {C} term _ answer => ∃ h : C = B, ∀ input, cast h (term.eval input) = answer input

section OriginalProblem
variable {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
  {A C : Type u}

/-- Readers and role permissions are explicit declared instrument data. A reader
alone does not license its use or identify it with a source instrumentation. -/
structure Readers (B : RepresentationContext P p) (A : Type u) where
  read : {E : Type u} → Term A E → E → B.Expression
  permitted : {E : Type u} → Term A E → (E → B.Expression) → Prop

def Readers.policy (readers : Readers B A) : RolePolicy A (Ans0 P p) where
  accepts := fun term value answer => readers.permitted term (readers.read term) ∧
    B.returns (readers.read term value) answer

/-- A fixed whole-output codec; the fallback never obtains a typing permission.
General declared readers can also interpret genuinely different output types. -/
def exactReaders (binding : Binding B A C) (fallback : B.Expression) : Readers B A := by
  classical
  exact {
    read := fun {E} _ value => if h : E = C then binding.expressionRead.symm (cast h value) else fallback
    permitted := fun {E} _ reader => ∃ h : E = C,
      reader = fun value => binding.expressionRead.symm (cast h value) }

theorem exact_readers_root_law (binding : Binding B A C) (fallback : B.Expression) (value : C) :
    (exactReaders binding fallback).read binding.program value = binding.expressionRead.symm value := by
  simp [exactReaders]

theorem exact_readers_permitted (binding : Binding B A C) (fallback : B.Expression)
    (term : Term A C) :
    (exactReaders binding fallback).permitted term ((exactReaders binding fallback).read term) := by
  refine ⟨rfl, ?_⟩
  funext value
  simp [exactReaders]

theorem exact_readers_reject_changed_map (binding : Binding B A C) (fallback : B.Expression)
    (term : Term A C) (reader : C → B.Expression) (different : reader ≠ binding.expressionRead.symm) :
    ¬ (exactReaders binding fallback).permitted term reader := by
  rintro ⟨h, same⟩
  have equalProof : h = rfl := Subsingleton.elim _ _
  apply different
  simpa [equalProof] using same

theorem exact_readers_reject_wrong_type (binding : Binding B A C) (fallback : B.Expression)
    {E : Type u} (term : Term A E) (different : E ≠ C) (input : A) (answer : Ans0 P p) :
    ¬ RoleAt (exactReaders binding fallback).policy term input answer := by
  intro accepted
  exact different accepted.1.choose

def replayContext (binding : Binding B A C) (readers : Readers B A)
    {E : Type u} (term : Term A E) : RepresentationContext P p :=
  { B with expression := fun U => readers.read term (term.eval (binding.inputRead U)) }

def OriginalReducedBoundary (binding : Binding B A C) (readers : Readers B A)
    {E : Type u} (selected : Term A E) (U : B.Structure) (answer : Ans0 P p) : Prop :=
  Subterm selected binding.program ∧
    Reduced binding.declaration readers.policy selected (binding.inputRead U) answer ∧
    RepresentationSAU (replayContext binding readers selected) U answer

theorem replay_certificate (binding : Binding B A C) (readers : Readers B A)
    {E : Type u} (term : Term A E) (U : B.Structure) (answer : Ans0 P p)
    (original : binding.CertifiedAt U answer)
    (sameRole : RoleAt readers.policy term (binding.inputRead U) answer) :
    RepresentationSAU (replayContext binding readers term) U answer := by
  obtain ⟨W⟩ := original.2
  refine ⟨?packet⟩
  exact {
    saturation := W.saturation
    strictness := W.strictness
    nonDescent := W.nonDescent
    auditedDescent := ⟨sameRole.2, W.resolution, W.audit⟩
    resolution := W.resolution
    audit := W.audit }

theorem original_reduced_boundary (binding : Binding B A C) (readers : Readers B A)
    (U : B.Structure) (answer : Ans0 P p) (original : binding.CertifiedAt U answer)
    (rootPermitted : readers.permitted binding.program (readers.read binding.program))
    (rootLaw : ∀ value, readers.read binding.program value = binding.expressionRead.symm value) :
    ∃ (E : Type u) (selected : Term A E), Subterm selected binding.program ∧
      Reduced binding.declaration readers.policy selected (binding.inputRead U) answer ∧
      RepresentationSAU (replayContext binding readers selected) U answer ∧
      ∀ label ∈ selected.labels, label ∈ registry := by
  have returned : RoleAt readers.policy binding.program (binding.inputRead U) answer := by
    refine ⟨rootPermitted, ?_⟩
    rw [rootLaw, bound_expression_exact binding U]
    obtain ⟨W⟩ := original.2
    exact W.auditedDescent.1
  obtain ⟨E, selected, occurs, reduced, _⟩ :=
    exists_reduced_subterm binding.declaration readers.policy binding.program
      (binding.inputRead U) answer original.1 returned
  exact ⟨E, selected, occurs, reduced,
    replay_certificate binding readers selected U answer original reduced.2.1,
    all_labels_registered selected⟩

theorem original_minimal_boundary (binding : Binding B A C) (U : B.Structure)
    (answer : Ans0 P p) (original : binding.CertifiedAt U answer) :
    ∃ (E : Type u) (selected : Term A E), Subterm selected binding.program ∧
      Reduced binding.declaration (exactReaders binding (B.expression U)).policy selected
        (binding.inputRead U) answer ∧
      RepresentationSAU (replayContext binding (exactReaders binding (B.expression U)) selected) U answer ∧
      ∀ label ∈ selected.labels, label ∈ registry := by
  exact original_reduced_boundary binding (exactReaders binding (B.expression U)) U answer original
    (exact_readers_permitted binding (B.expression U) binding.program)
    (exact_readers_root_law binding (B.expression U))

theorem original_boundary_exists (binding : Binding B A C) (U : B.Structure)
    (answer : Ans0 P p) (original : binding.CertifiedAt U answer) :
    ∃ (E : Type u) (selected : Term A E),
      OriginalReducedBoundary binding (exactReaders binding (B.expression U)) selected U answer ∧
      ∀ label ∈ selected.labels, label ∈ registry := by
  obtain ⟨E, selected, occurs, reduced, certificate, labels⟩ :=
    original_minimal_boundary binding U answer original
  exact ⟨E, selected, ⟨occurs, reduced, certificate⟩, labels⟩

end OriginalProblem
end SixBirdsSAU.Framework.BasicAuditReduction
end
