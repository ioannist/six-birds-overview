import LeverageLayers.Dependency

namespace LeverageLayers
universe u v w

/-- A finite proof-carrying rooted tree, indexed by its root obligation.
Internal nodes have a nonempty finite family of children. All leaves and rules
are proved in the same ambient Lean context Γ and on the same domain S. -/
inductive ObligationLadder {X : Type u} (S : X → Prop) : (X → Prop) → Type u where
  | leaf {R : X → Prop} (discharged : ∀ x, S x → R x) : ObligationLadder S R
  | node {R : X → Prop} (n : ℕ) (goals : Fin (n + 1) → X → Prop)
      (children : ∀ i, ObligationLadder S (goals i))
      (rule : ∀ x, S x → (∀ i, goals i x) → R x) : ObligationLadder S R

/-- L1-T12: structural induction discharges each child before applying its parent's rule. -/
theorem ObligationLadder.sound {X : Type u} {S R : X → Prop}
    (ladder : ObligationLadder S R) : ∀ x, S x → R x := by
  induction ladder with
  | leaf discharged => exact discharged
  | node n goals children rule ih =>
    intro x hx
    exact rule x hx (fun i => ih i x hx)

/-- The number of nodes is a natural number, since every node has finitely many children. -/
def ObligationLadder.nodeCount {X : Type u} {S R : X → Prop} : ObligationLadder S R → ℕ
  | .leaf _ => 1
  | .node _ _ children _ => 1 + ∑ i, (children i).nodeCount

/-- Assemble an existing Certificate on the conditional domain supplied by the children.
Its applicability uses the bridge, rather than assuming the parent's conclusion. -/
def ladderConditionalCertificate {X : Type u} {S R : X → Prop} {n : ℕ}
    (goals : Fin (n + 1) → X → Prop) {A : Type w}
    (e : X → A) (H G : A → Prop)
    (bridge : ∀ x, S x → (∀ i, goals i x) → H (e x))
    (law : ∀ a, H a → G a) (returns : ∀ x, S x → G (e x) → R x) :
    Certificate (fun x => S x ∧ ∀ i, goals i x) R where
  A := A
  e := e
  H := H
  G := G
  applicable := fun x hx => bridge x hx.1 hx.2
  law := law
  returns := fun x hx hg => returns x hx.1 hg

/-- L1-T12 certificate corollary: an internal rule assembled by applicability, law and return. -/
def ObligationLadder.certificateNode {X : Type u} {S R : X → Prop} {n : ℕ}
    (goals : Fin (n + 1) → X → Prop)
    (children : ∀ i, ObligationLadder S (goals i)) {A : Type w}
    (e : X → A) (H G : A → Prop)
    (bridge : ∀ x, S x → (∀ i, goals i x) → H (e x))
    (law : ∀ a, H a → G a) (returns : ∀ x, S x → G (e x) → R x) :
    ObligationLadder S R :=
  .node n goals children (fun x hx hc =>
    (ladderConditionalCertificate goals e H G bridge law returns).conclusion x ⟨hx, hc⟩)

/-- Closure-certificate version, returning through the faithful translation to the parent target. -/
def ObligationLadder.closureNode {X : Type u} {S : X → Prop} {n : ℕ}
    (tr : Translation.{u,v} X) (goals : Fin (n + 1) → X → Prop)
    (children : ∀ i, ObligationLadder S (goals i)) {A : Type w}
    (e : X → A) (H G : A → Prop)
    (bridge : ∀ x, S x → (∀ i, goals i x) → H (e x))
    (law : ∀ a, H a → G a)
    (returns : ∀ x, S x → G (e x) → tr.Q (tr.τ x)) : ObligationLadder S tr.P :=
  .node n goals children (fun x hx hc => certificate_soundness tr
    (ladderConditionalCertificate goals e H G bridge law returns) x ⟨hx, hc⟩)

/-- L1-T12 closure-certificate soundness corollary, with discharged child subtrees. -/
theorem ObligationLadder.closureNode_sound {X : Type u} {S : X → Prop} {n : ℕ}
    (tr : Translation.{u,v} X) (goals : Fin (n + 1) → X → Prop)
    (children : ∀ i, ObligationLadder S (goals i)) {A : Type w}
    (e : X → A) (H G : A → Prop)
    (bridge : ∀ x, S x → (∀ i, goals i x) → H (e x))
    (law : ∀ a, H a → G a)
    (returns : ∀ x, S x → G (e x) → tr.Q (tr.τ x)) : ∀ x, S x → tr.P x :=
  (ObligationLadder.closureNode tr goals children e H G bridge law returns).sound

/-- Dependency accounting attached to the same ladder. Child assumptions contribute
their proved dependencies; their obligation labels are not new external premises. -/
inductive ObligationLadder.Audit {X : Type u} {S : X → Prop} {Lab : Type v}
    (Forb : Set Lab) : {R : X → Prop} → ObligationLadder S R → Set Lab → Prop where
  | leaf {R : X → Prop} {discharged : ∀ x, S x → R x} {dep : Set Lab}
      (free : ForbiddenFree Forb dep) : Audit Forb (.leaf discharged) dep
  | node {R : X → Prop} {n : ℕ} {goals : Fin (n + 1) → X → Prop}
      {children : ∀ i, ObligationLadder S (goals i)}
      {rule : ∀ x, S x → (∀ i, goals i x) → R x}
      {rules bridges output : Set Lab} {inputs : Fin (n + 1) → Set Lab}
      (childAudits : ∀ i, Audit Forb (children i) (inputs i))
      (rulesFree : ForbiddenFree Forb rules) (bridgesFree : ForbiddenFree Forb bridges)
      (soundMove : SoundMove (rules ∪ bridges) output inputs) :
      Audit Forb (.node n goals children rule) output

/-- Reduce ladder accounting to the existing L1-T5 sound-move derivation discipline. -/
theorem ObligationLadder.Audit.toDerivation {X : Type u} {S R : X → Prop}
    {Lab : Type v} {Forb dep : Set Lab} {ladder : ObligationLadder S R}
    (audit : ladder.Audit Forb dep) : AuditedDerivation Forb dep := by
  induction audit with
  | leaf free => exact .input free
  | node childAudits rulesFree bridgesFree soundMove ih =>
    exact .move soundMove (Set.disjoint_union_left.mpr ⟨rulesFree, bridgesFree⟩) ih

/-- L1-T12 accounting corollary: forbidden-free leaves, rules and bridges give a forbidden-free root. -/
theorem ObligationLadder.Audit.oracleFree {X : Type u} {S R : X → Prop}
    {Lab : Type v} {Forb dep : Set Lab} {ladder : ObligationLadder S R}
    (audit : ladder.Audit Forb dep) : ForbiddenFree Forb dep :=
  derivation_preserves audit.toDerivation

namespace FS15
/-- An edge points from an obligation to its dependency. -/
def graph (v child : Fin 2) : Prop := v ≠ child
def A : Prop := (0 : ℕ) = 1
def B : Prop := (2 : ℕ) = 3
def obligation (v : Fin 2) : Prop := if v = 0 then A else B

theorem cycle : graph 0 1 ∧ graph 1 0 ∧ (0 : Fin 2) ≠ 1 := by unfold graph; decide

theorem not_A : ¬A := by unfold A; decide
theorem not_B : ¬B := by unfold B; decide

theorem local_implications : (B → A) ∧ (A → B) :=
  ⟨fun hb => (not_B hb).elim, fun ha => (not_A ha).elim⟩

theorem local_rules : ∀ v child, graph v child → obligation child → obligation v := by
  unfold graph obligation A B
  decide
theorem no_leaves : ∀ v, ∃ child, graph v child := by unfold graph; decide
theorem conclusions_false : ∀ v, ¬obligation v := by unfold obligation A B; decide

/-- FS15: the cyclic local rules hold but discharge neither false conclusion. -/
theorem countermodel :
    (graph 0 1 ∧ graph 1 0) ∧ (B → A) ∧ (A → B) ∧ ¬A ∧ ¬B ∧
    (∀ v, ∃ child, graph v child) :=
  ⟨⟨cycle.1, cycle.2.1⟩, local_implications.1, local_implications.2, not_A, not_B, no_leaves⟩
end FS15
end LeverageLayers
