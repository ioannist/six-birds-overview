import SixBirdsSAU.Framework.TraceBoundary

/-!
Raw lower uses and original acceptance checks. Final visibility is derived from
actual subject matching and the original nonclaim register, not supplied as a
final-visibility or global boundary witness. Source meanings remain explicit.
-/
namespace SixBirdsSAU.Framework.AcceptedTrace
open TraceBoundary TraceCut
universe u v

variable {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : TraceBoundary.Data.{u,v} n F IB)
    {Γ₀ : NativeLowerProfile.Scope F} (scope : TraceBoundary.Scope data Γ₀)

abbrev Values := (node : Fin n) → data.Object node

/-- These functions receive actual node values and raw records. Subject binding
is distinct from policy acceptance of a possibly misattributed claim. -/
structure Policy where
  literal : (node : Fin n) → data.Object node → IB.Claim
  subject : (node : Fin n) → data.Object node → IB.Claim → Prop
  lowerUses : List (Fin n)
  sourceAudit : Values data → List IB.Claim → Prop
  provenanceAudit : Values data → List IB.Claim → Prop
  replayAudit : Values data → List (TraceBoundary.Step n IB) → Prop
  thresholdAudit : Values data → List IB.Claim → Prop

variable (policy : Policy data)

def Forbidden (claim : IB.Claim) : Prop :=
  IB.nonclaimRegister claim ∨ claim ∈ data.nonclaimRecords

def LiteralChecks (node : Fin n) : Prop :=
  let claim := policy.literal node (data.object node)
  policy.subject node (data.object node) claim ∧
  IB.theta claim ∧ IB.sourcePolicy claim ∧ IB.auditPolicy claim ∧ ¬ Forbidden data claim

/-- A suppressed object is internal until a checked bridge has supplied its
lower status. Every node asserted at the lower layer is recorded explicitly. -/
def SuppressedHandled : Prop :=
  ∀ node, IB.vis (policy.literal node (data.object node)) = .suppressed →
    (data.promoted node = true ∧ node ∉ policy.lowerUses) ∨
    ∃ step ∈ data.steps, step.target = node ∧ TraceBoundary.StepChecks data scope step

/-- Source acceptance at the same original profile and instruments. Primitive
source/provenance/replay meanings and the nonclaim subject interpretation are
tested here; no SAU conclusion, final visibility or boundary proof is a field. -/
structure Accepted : Prop where
  typed : TraceBoundary.Typed data scope
  finalAnswer : ∃ answer, data.lowerRead data.final (data.object data.final) =
    some (F.query (.answer answer)) ∧ NativeLowerProfile.acceptedAnswer F Γ₀ answer
  finalUsed : data.final ∈ policy.lowerUses
  bridgesAdmissible : ∀ step ∈ data.steps, IB.bridgePolicy step.bridge
  suppressedHandled : SuppressedHandled data scope policy
  sourceAudit : policy.sourceAudit data.object data.auditRecords
  provenanceAudit : policy.provenanceAudit data.object data.auditRecords
  replayAudit : policy.replayAudit data.object data.steps
  thresholdAudit : policy.thresholdAudit data.object data.auditRecords
  recordsChecked : ∀ record ∈ data.auditRecords,
    IB.theta record ∧ IB.sourcePolicy record ∧ IB.auditPolicy record
  lowerUsesChecked : ∀ node ∈ policy.lowerUses, LiteralChecks data policy node
  hiddenBlocked : ∀ node, TraceBoundary.Hidden data scope node →
    policy.subject node (data.object node) (policy.literal node (data.object node)) →
    Forbidden data (policy.literal node (data.object node))

theorem lower_use_visible (accepted : Accepted data scope policy) (node : Fin n)
    (used : node ∈ policy.lowerUses) : TraceBoundary.LowerVisible data scope node := by
  classical
  by_contra hidden
  have checks := accepted.lowerUsesChecked node used
  exact checks.2.2.2.2 (accepted.hiddenBlocked node
    (TraceBoundary.hidden_of_not_visible data scope node hidden) checks.1)

theorem final_visible (accepted : Accepted data scope policy) :
    TraceBoundary.LowerVisible data scope data.final :=
  lower_use_visible data scope policy accepted data.final accepted.finalUsed

theorem accepted_boundary_existence (accepted : Accepted data scope policy)
    (hiddenAncestor : ∃ hidden, TraceBoundary.Hidden data scope hidden ∧
      Reach (TraceBoundary.graph data scope) hidden data.final) :
    ∃ node, TraceBoundary.Boundary data scope node := by
  have visible := final_visible data scope policy accepted
  exact TraceBoundary.boundary_existence data scope accepted.typed visible hiddenAncestor

/-- The checked step is on the actual final dependency cone; an unrelated
audited branch cannot supply the crossing required by accepted hidden use. -/
theorem checked_final_crossing (accepted : Accepted data scope policy)
    (hiddenAncestor : ∃ hidden, TraceBoundary.Hidden data scope hidden ∧
      Reach (TraceBoundary.graph data scope) hidden data.final) :
    ∃ step ∈ data.steps, TraceBoundary.Hidden data scope step.source ∧
      TraceBoundary.LowerVisible data scope step.target ∧
      Reach (TraceBoundary.graph data scope) step.target data.final ∧
      TraceBoundary.StepChecks data scope step := by
  obtain ⟨hidden, isHidden, path⟩ := hiddenAncestor
  obtain ⟨parent, target, _, edge, after, parentHidden, targetVisible⟩ :=
    TraceBoundary.visible_crossing data scope path isHidden.2
      (final_visible data scope policy accepted)
  obtain ⟨step, member, source, destination, checked⟩ :=
    accepted.typed.2 parent target edge parentHidden targetVisible
  exact ⟨step, member, source.symm ▸ parentHidden, destination.symm ▸ targetVisible,
    destination.symm ▸ after, checked⟩

/-- A checked crossing after the last hidden final ancestor has a genuinely
visible final continuation. This derives the structural terminal boundary;
it supplies neither mathematical non-descent nor contraction/replacement laws. -/
theorem terminal_checked_boundary (accepted : Accepted data scope policy)
    (hiddenAncestor : ∃ hidden, TraceBoundary.Hidden data scope hidden ∧
      Reach (TraceBoundary.graph data scope) hidden data.final) :
    ∃ cut step, TraceBoundary.Hidden data scope cut ∧
      Reach (TraceBoundary.graph data scope) cut data.final ∧ cut.val < data.final.val ∧
      step ∈ data.steps ∧ step.source = cut ∧ cut.val < step.target.val ∧
      TraceBoundary.Boundary data scope step.target ∧ TraceBoundary.StepChecks data scope step ∧
      (∀ node, cut.val < node.val → Reach (TraceBoundary.graph data scope) node data.final →
        TraceBoundary.LowerVisible data scope node) ∧
      (∀ node, Reach (TraceBoundary.graph data scope) step.target node →
        Reach (TraceBoundary.graph data scope) node data.final → TraceBoundary.LowerVisible data scope node) := by
  have finalVisible := final_visible data scope policy accepted
  have someHidden : ∃ hidden, TraceCut.HiddenAncestor (TraceBoundary.graph data scope) hidden := by
    obtain ⟨hidden, hiddenProof, path⟩ := hiddenAncestor
    exact ⟨hidden, hiddenProof.2, path⟩
  obtain ⟨cut, hidden, beforeFinal, suffix, _⟩ :=
    TraceCut.terminal_cut (TraceBoundary.graph data scope) finalVisible someHidden
  have cutHidden := TraceBoundary.hidden_of_not_visible data scope cut hidden.1
  have nextExists : ∃ next, data.edge cut next ∧
      Reach (TraceBoundary.graph data scope) next data.final := by
    cases hidden.2 with
    | refl => exact False.elim (hidden.1 finalVisible)
    | step edge path => exact ⟨_, edge, path⟩
  obtain ⟨next, edge, tail⟩ := nextExists
  have after := data.earlier edge
  have nextVisible := suffix next after tail
  obtain ⟨step, member, source, destination, checked⟩ :=
    accepted.typed.2 cut next edge cutHidden nextVisible
  have boundary : TraceBoundary.Boundary data scope next :=
    ⟨nextVisible, tail, ⟨cut, cutHidden, .step edge (.refl _)⟩,
      fun parent incoming hidden => accepted.typed.2 parent next incoming hidden nextVisible⟩
  refine ⟨cut, step, cutHidden, hidden.2, beforeFinal, member, source,
    destination.symm ▸ after, destination.symm ▸ boundary, checked, suffix, ?_⟩
  intro node fromBoundary toFinal
  have later := fromBoundary.le
  rw [destination] at later
  exact suffix node (by omega) toFinal

/-- A finite trace with no checked hidden-to-lower descent in its final cone
cannot have accepted hidden use. Source strictness and saturation are extra. -/
theorem no_descent_free_hidden_layer
    (noDescent : ∀ step ∈ data.steps, TraceBoundary.Hidden data scope step.source →
      Reach (TraceBoundary.graph data scope) step.target data.final →
      ¬ TraceBoundary.StepChecks data scope step) :
    ¬ (Accepted data scope policy ∧ ∃ hidden, TraceBoundary.Hidden data scope hidden ∧
      Reach (TraceBoundary.graph data scope) hidden data.final) := by
  rintro ⟨accepted, hidden⟩
  obtain ⟨step, member, isHidden, _, after, checked⟩ :=
    checked_final_crossing data scope policy accepted hidden
  exact noDescent step member isHidden after checked

/-- This excludes even accepted hidden use without requiring the additional
source saturation and strictness conditions. It does not prove essentiality. -/
theorem no_hidden_use_without_boundary
    (emptyBoundary : ∀ node, ¬ TraceBoundary.Boundary data scope node) :
    ¬ (Accepted data scope policy ∧ ∃ hidden, TraceBoundary.Hidden data scope hidden ∧
      Reach (TraceBoundary.graph data scope) hidden data.final) := by
  rintro ⟨accepted, hidden⟩
  obtain ⟨node, boundary⟩ := accepted_boundary_existence data scope policy accepted hidden
  exact emptyBoundary node boundary

theorem false_subject_blocks (node : Fin n) (used : node ∈ policy.lowerUses)
    (wrong : ¬ policy.subject node (data.object node) (policy.literal node (data.object node))) :
    ¬ Accepted data scope policy := fun accepted => wrong (accepted.lowerUsesChecked node used).1

theorem forbidden_literal_blocks (node : Fin n) (used : node ∈ policy.lowerUses)
    (blocked : Forbidden data (policy.literal node (data.object node))) :
    ¬ Accepted data scope policy :=
  fun accepted => (accepted.lowerUsesChecked node used).2.2.2.2 blocked

end SixBirdsSAU.Framework.AcceptedTrace
