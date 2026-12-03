import SixBirdsSAU.Framework.TraceCut
import SixBirdsSAU.Framework.NativeLowerProfile
import SixBirdsSAU.Framework.VisibilityAudit

/-!
Boundary extraction from actual node objects, rule codes and declared bridge
records. Lower records use the complete original instrument, including records
outside its posed candidate/answer queries. Crossing checks are local source
typing obligations; no global boundary-existence conclusion is stored.
-/
namespace SixBirdsSAU.Framework.TraceBoundary
open TraceCut
universe u v

structure Step (n : Nat) (IB : Instrument) where
  source : Fin n
  target : Fin n
  bridge : IB.Bridge
  record : IB.Claim

structure Data (n : Nat) (F : NativeLowerProfile.Profile) (IB : Instrument) where
  edge : Fin n → Fin n → Prop
  earlier : ∀ {a b}, edge a b → a.val < b.val
  Object : Fin n → Type u
  object : (node : Fin n) → Object node
  Rule : Fin n → Type v
  rule : (node : Fin n) → Rule node
  bridgeCode : (node : Fin n) → Rule node → Option IB.Bridge
  ownRead : (node : Fin n) → Object node → IB.Claim
  lowerRead : (node : Fin n) → Object node → Option F.instrument.Claim
  promoted : Fin n → Bool
  steps : List (Step n IB)
  auditRecords : List IB.Claim
  nonclaimRecords : List IB.Claim
  final : Fin n

variable {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : Data.{u,v} n F IB)

/-- Primitive rule and discharge meanings, plus the unchanged lower visibility
ledger. Their identification with a source trace is an explicit typing input. -/
structure Scope (Γ₀ : NativeLowerProfile.Scope F) where
  ruleLegal : (node : Fin n) → data.Rule node → data.Object node → Prop
  discharge : (step : Step n IB) → data.Object step.source → data.Object step.target → Prop
  lowerVisibility : VisibilityAudit F.instrument
  sameBridges : lowerVisibility.visibilityBridges = Γ₀.bridges
  sameAnswerRecords : ∀ b a,
    lowerVisibility.bridgesRecord b (F.query (.answer a)) ↔ Γ₀.records b a

variable {Γ₀ : NativeLowerProfile.Scope F} (scope : Scope data Γ₀)

def LowerChecks (record : F.instrument.Claim) : Prop :=
  (F.instrument.vis record = .visible ∨ scope.lowerVisibility.Bridged record) ∧
  F.instrument.theta record ∧ F.instrument.sourcePolicy record ∧
  F.instrument.auditPolicy record ∧ ¬ F.instrument.nonclaimRegister record

def StepChecks (step : Step n IB) : Prop :=
  data.edge step.source step.target ∧
  data.bridgeCode step.target (data.rule step.target) = some step.bridge ∧
  data.ownRead step.target (data.object step.target) = step.record ∧
  scope.discharge step (data.object step.source) (data.object step.target) ∧
  IB.bridgePolicy step.bridge ∧
  IB.theta step.record ∧ IB.sourcePolicy step.record ∧
  IB.auditPolicy step.record ∧ ¬ IB.nonclaimRegister step.record ∧
  ∃ lower, data.lowerRead step.target (data.object step.target) = some lower ∧
    LowerChecks data scope lower

def LowerVisible (node : Fin n) : Prop :=
  data.promoted node = false ∨
    ∃ step ∈ data.steps, step.target = node ∧ StepChecks data scope step

def Hidden (node : Fin n) : Prop := data.promoted node = true ∧ ¬ LowerVisible data scope node

/-- A checked bridge cannot expose a target claim forbidden by its original
instrument. The claim is read from the actual target object. -/
theorem checked_target_not_forbidden (step : Step n IB)
    (checked : StepChecks data scope step) :
    ¬ IB.nonclaimRegister (data.ownRead step.target (data.object step.target)) := by
  rcases checked with ⟨_, _, subject, _, _, _, _, _, allowed, _⟩
  rw [subject]
  exact allowed

/-- Promotion labels alone do not determine hiddenness. The full checked
target conditions prevent a forbidden promoted source from becoming visible. -/
theorem promoted_forbidden_hidden (node : Fin n)
    (promoted : data.promoted node = true)
    (forbidden : IB.nonclaimRegister (data.ownRead node (data.object node))) :
    Hidden data scope node := by
  refine ⟨promoted, ?_⟩
  rintro (lower | ⟨step, _, target, checked⟩)
  · rw [promoted] at lower
    cases lower
  · have allowed := checked_target_not_forbidden data scope step checked
    rw [target] at allowed
    exact allowed forbidden

def graph : Trace n where
  edge := data.edge
  earlier := data.earlier
  visible := LowerVisible data scope
  final := data.final

def IncomingDischarged (node : Fin n) : Prop :=
  ∀ parent, data.edge parent node → Hidden data scope parent →
    ∃ step ∈ data.steps, step.source = parent ∧ step.target = node ∧ StepChecks data scope step

def Typed : Prop :=
  (∀ node, scope.ruleLegal node (data.rule node) (data.object node)) ∧
  ∀ parent node, data.edge parent node → Hidden data scope parent →
    LowerVisible data scope node →
    ∃ step ∈ data.steps, step.source = parent ∧ step.target = node ∧ StepChecks data scope step

def Boundary (node : Fin n) : Prop :=
  LowerVisible data scope node ∧ Reach (graph data scope) node data.final ∧
  (∃ hidden, Hidden data scope hidden ∧ Reach (graph data scope) hidden node) ∧
  IncomingDischarged data scope node

theorem hidden_of_not_visible (node : Fin n) (hidden : ¬ LowerVisible data scope node) :
    Hidden data scope node := by
  refine ⟨?_, hidden⟩
  cases layer : data.promoted node with
  | false => exact False.elim (hidden (Or.inl layer))
  | true => rfl

/-- Locate an actual hidden-to-visible edge on the original selected path. -/
theorem visible_crossing {start finish : Fin n}
    (path : Reach (graph data scope) start finish)
    (startHidden : ¬ LowerVisible data scope start) (finishVisible : LowerVisible data scope finish) :
    ∃ parent node, Reach (graph data scope) start parent ∧ data.edge parent node ∧
      Reach (graph data scope) node finish ∧ Hidden data scope parent ∧ LowerVisible data scope node := by
  induction path with
  | refl => exact False.elim (startHidden finishVisible)
  | @step start next finish edge tail ih =>
    by_cases visible : LowerVisible data scope next
    · exact ⟨start, next, .refl _, edge, tail,
        hidden_of_not_visible data scope start startHidden, visible⟩
    · obtain ⟨parent, node, beforePath, crossing, suffix, hidden, shown⟩ := ih visible finishVisible
      exact ⟨parent, node, .step edge beforePath, crossing, suffix, hidden, shown⟩

/-- Source boundary existence needs only typed crossings, a visible final
answer and a hidden ancestor. Saturation and a strictness pair are unnecessary.
This does not infer lawful replacement, essentiality or a lower-only suffix. -/
theorem boundary_existence (typed : Typed data scope)
    (finalVisible : LowerVisible data scope data.final)
    (hiddenAncestor : ∃ hidden, Hidden data scope hidden ∧
      Reach (graph data scope) hidden data.final) :
    ∃ node, Boundary data scope node := by
  obtain ⟨hidden, hiddenProof, path⟩ := hiddenAncestor
  obtain ⟨parent, node, _, crossing, suffix, hiddenParent, visible⟩ :=
    visible_crossing data scope path hiddenProof.2 finalVisible
  exact ⟨node, visible, suffix, ⟨parent, hiddenParent, .step crossing (.refl _)⟩,
    fun incoming edge hidden => typed.2 incoming node edge hidden visible⟩

theorem boundary_has_actual_step (typed : Typed data scope) (node : Fin n)
    (boundary : Boundary data scope node) :
    ∃ step ∈ data.steps, StepChecks data scope step := by
  obtain ⟨hidden, hiddenProof, path⟩ := boundary.2.2.1
  obtain ⟨parent, target, _, edge, _, parentHidden, targetVisible⟩ :=
    visible_crossing data scope path hiddenProof.2 boundary.1
  obtain ⟨step, member, _, _, checked⟩ := typed.2 parent target edge parentHidden targetVisible
  exact ⟨step, member, checked⟩

end SixBirdsSAU.Framework.TraceBoundary
