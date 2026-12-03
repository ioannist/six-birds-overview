import SixBirdsSAU.Framework.AcceptedTrace
import Mathlib.Data.Finset.Sort

/-!
Actual node deletion in an original finite trace. A predecessor-closed set
containing the final node is reindexed in its original order. Objects, rules,
readouts, instruments and kept bridge records retain their original meanings.
Local typing and current source-use ancestry are derived to survive. Arbitrary
global audits of deleted records are not claimed to survive this construction.
-/
noncomputable section
namespace SixBirdsSAU.Framework.TraceRestriction
open TraceBoundary TraceCut AcceptedTrace
universe u v

variable {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : TraceBoundary.Data.{u,v} n F IB)

def rawGraph : Trace n := ⟨data.edge, data.earlier, fun _ => True, data.final⟩

structure Selection where
  nodes : Finset (Fin n)
  finalMem : data.final ∈ nodes
  predecessorClosed : ∀ {source target}, data.edge source target → target ∈ nodes → source ∈ nodes

def ancestorSelection : Selection data where
  nodes := by
    classical
    exact Finset.univ.filter (fun node => Reach (rawGraph data) node data.final)
  finalMem := by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact .refl _
  predecessorClosed := by
    classical
    intro source target edge ancestor
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ancestor ⊢
    exact .step edge ancestor

variable (selected : Selection data)

def lift : Fin selected.nodes.card ↪o Fin n := selected.nodes.orderEmbOfFin rfl

def index (node : Fin n) (member : node ∈ selected.nodes) : Fin selected.nodes.card :=
  (selected.nodes.orderIsoOfFin rfl).symm ⟨node, member⟩

theorem lift_mem (node : Fin selected.nodes.card) : lift data selected node ∈ selected.nodes :=
  selected.nodes.orderEmbOfFin_mem rfl node

@[simp] theorem lift_index (node : Fin n) (member : node ∈ selected.nodes) :
    lift data selected (index data selected node member) = node := by
  exact congrArg Subtype.val ((selected.nodes.orderIsoOfFin rfl).apply_symm_apply ⟨node, member⟩)

@[simp] theorem index_lift (node : Fin selected.nodes.card)
    (member : lift data selected node ∈ selected.nodes) :
    index data selected (lift data selected node) member = node := by
  apply (lift data selected).injective
  simp

def liftStep (step : Step selected.nodes.card IB) : Step n IB :=
  ⟨lift data selected step.source, lift data selected step.target, step.bridge, step.record⟩

def lowerStep (step : Step n IB) (source : step.source ∈ selected.nodes)
    (target : step.target ∈ selected.nodes) : Step selected.nodes.card IB :=
  ⟨index data selected step.source source, index data selected step.target target, step.bridge, step.record⟩

@[simp] theorem lift_lower_step (step : Step n IB) (source : step.source ∈ selected.nodes)
    (target : step.target ∈ selected.nodes) :
    liftStep data selected (lowerStep data selected step source target) = step := by
  cases step
  simp [liftStep, lowerStep]

@[simp] theorem lower_lift_step (step : Step selected.nodes.card IB)
    (source : (liftStep data selected step).source ∈ selected.nodes)
    (target : (liftStep data selected step).target ∈ selected.nodes) :
    lowerStep data selected (liftStep data selected step) source target = step := by
  cases step
  simp [liftStep, lowerStep]

def mapStep (step : Step n IB) : Option (Step selected.nodes.card IB) := by
  classical
  exact if source : step.source ∈ selected.nodes then
    if target : step.target ∈ selected.nodes then some (lowerStep data selected step source target)
    else none
  else none

def restricted : TraceBoundary.Data selected.nodes.card F IB where
  edge source target := data.edge (lift data selected source) (lift data selected target)
  earlier := by
    intro source target edge
    exact (lift data selected).lt_iff_lt.mp (data.earlier edge)
  Object node := data.Object (lift data selected node)
  object node := data.object (lift data selected node)
  Rule node := data.Rule (lift data selected node)
  rule node := data.rule (lift data selected node)
  bridgeCode node := data.bridgeCode (lift data selected node)
  ownRead node := data.ownRead (lift data selected node)
  lowerRead node := data.lowerRead (lift data selected node)
  promoted node := data.promoted (lift data selected node)
  steps := data.steps.filterMap (mapStep data selected)
  auditRecords := data.auditRecords
  nonclaimRecords := data.nonclaimRecords
  final := index data selected data.final selected.finalMem

def restrictedScope {Γ₀ : NativeLowerProfile.Scope F} (scope : TraceBoundary.Scope data Γ₀) :
    TraceBoundary.Scope (restricted data selected) Γ₀ where
  ruleLegal node := scope.ruleLegal (lift data selected node)
  discharge step := scope.discharge (liftStep data selected step)
  lowerVisibility := scope.lowerVisibility
  sameBridges := scope.sameBridges
  sameAnswerRecords := scope.sameAnswerRecords

/-- A value audit may keep removed values as an explicitly unchanged archive.
Retained coordinates come from the current restricted value family. This is
not an interpretation of current graph/layer metadata in the old graph. -/
def restoreValues (values : Values (restricted data selected)) : Values data := by
  classical
  exact fun node => if member : node ∈ selected.nodes then
    cast (congrArg data.Object (lift_index data selected node member))
      (values (index data selected node member))
    else data.object node

theorem cast_object {source target : Fin n} (same : source = target) :
    cast (congrArg data.Object same) (data.object source) = data.object target := by
  cases same
  rfl

@[simp] theorem restore_actual_values :
    restoreValues data selected (restricted data selected).object = data.object := by
  classical
  funext node
  unfold restoreValues
  split
  · rename_i member
    exact cast_object data (lift_index data selected node member)
  · rfl

theorem step_mem_iff (step : Step selected.nodes.card IB) :
    step ∈ (restricted data selected).steps ↔ liftStep data selected step ∈ data.steps := by
  classical
  change step ∈ data.steps.filterMap (mapStep data selected) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨old, member, mapped⟩
    unfold mapStep at mapped
    split at mapped
    · split at mapped
      · have same := Option.some.inj mapped
        rw [← same, lift_lower_step]
        exact member
      · cases mapped
    · cases mapped
  · intro member
    refine ⟨liftStep data selected step, member, ?_⟩
    have source : (liftStep data selected step).source ∈ selected.nodes := lift_mem data selected step.source
    have target : (liftStep data selected step).target ∈ selected.nodes := lift_mem data selected step.target
    simp only [mapStep, dif_pos source, dif_pos target, lower_lift_step]

variable {Γ₀ : NativeLowerProfile.Scope F} (scope : TraceBoundary.Scope data Γ₀)

theorem step_checks_iff (step : Step selected.nodes.card IB) :
    StepChecks (restricted data selected) (restrictedScope data selected scope) step ↔
      StepChecks data scope (liftStep data selected step) := Iff.rfl

theorem visibility_iff (node : Fin selected.nodes.card) :
    LowerVisible (restricted data selected) (restrictedScope data selected scope) node ↔
      LowerVisible data scope (lift data selected node) := by
  constructor
  · rintro (lower | ⟨step, member, target, checked⟩)
    · exact Or.inl lower
    · refine Or.inr ⟨liftStep data selected step, (step_mem_iff data selected step).mp member, ?_, checked⟩
      exact congrArg (lift data selected) target
  · rintro (lower | ⟨step, member, target, checked⟩)
    · exact Or.inl lower
    · have targetMem : step.target ∈ selected.nodes := target.symm ▸ lift_mem data selected node
      have sourceMem := selected.predecessorClosed checked.1 targetMem
      let newStep := lowerStep data selected step sourceMem targetMem
      refine Or.inr ⟨newStep, ?_, ?_, ?_⟩
      · apply (step_mem_iff data selected newStep).mpr
        simpa [newStep] using member
      · apply (lift data selected).injective
        simpa [newStep, lowerStep] using target
      · apply (step_checks_iff data selected scope newStep).mpr
        simpa [newStep] using checked

theorem hidden_iff (node : Fin selected.nodes.card) :
    Hidden (restricted data selected) (restrictedScope data selected scope) node ↔
      Hidden data scope (lift data selected node) := by
  unfold Hidden
  rw [visibility_iff data selected scope node]
  rfl

theorem restricted_typed (typed : Typed data scope) :
    Typed (restricted data selected) (restrictedScope data selected scope) := by
  refine ⟨fun node => typed.1 (lift data selected node), ?_⟩
  intro parent node edge hidden visible
  obtain ⟨step, member, source, target, checked⟩ := typed.2
    (lift data selected parent) (lift data selected node) edge
    ((hidden_iff data selected scope parent).mp hidden)
    ((visibility_iff data selected scope node).mp visible)
  have sourceMem : step.source ∈ selected.nodes := source.symm ▸ lift_mem data selected parent
  have targetMem : step.target ∈ selected.nodes := target.symm ▸ lift_mem data selected node
  let newStep := lowerStep data selected step sourceMem targetMem
  refine ⟨newStep, ?_, ?_, ?_, ?_⟩
  · apply (step_mem_iff data selected newStep).mpr
    simpa [newStep] using member
  · apply (lift data selected).injective
    simpa [newStep, lowerStep] using source
  · apply (lift data selected).injective
    simpa [newStep, lowerStep] using target
  · apply (step_checks_iff data selected scope newStep).mpr
    simpa [newStep] using checked

theorem path_lifts {source target : Fin selected.nodes.card}
    (path : Reach (rawGraph (restricted data selected)) source target) :
    Reach (rawGraph data) (lift data selected source) (lift data selected target) := by
  induction path with
  | refl => exact .refl _
  | step edge _ ih => exact .step edge ih

/-- Every original path ending at a retained node stays inside a
predecessor-closed selection. No ancestry theorem is an input field. -/
theorem path_restricts {source target : Fin n} (targetMem : target ∈ selected.nodes)
    (path : Reach (rawGraph data) source target) :
    ∃ sourceMem : source ∈ selected.nodes,
      Reach (rawGraph (restricted data selected)) (index data selected source sourceMem)
        (index data selected target targetMem) := by
  induction path with
  | refl => exact ⟨targetMem, .refl _⟩
  | @step source next target edge tail ih =>
    obtain ⟨nextMem, rest⟩ := ih targetMem
    have sourceMem := selected.predecessorClosed edge nextMem
    refine ⟨sourceMem, .step (b := index data selected next nextMem) ?_ rest⟩
    simpa [rawGraph, restricted] using edge

/-- Current promoted-source use depends on actual objects, labels and paths.
It is evaluated on the new trace, not an archived original graph. -/
def LiveSourceUse (sourceClaim : (node : Fin n) → data.Object node → Prop) : Prop :=
  ∃ node, data.promoted node = true ∧ sourceClaim node (data.object node) ∧
    Reach (rawGraph data) node data.final

theorem live_source_use_preserved (sourceClaim : (node : Fin n) → data.Object node → Prop) :
    LiveSourceUse (restricted data selected) (fun node => sourceClaim (lift data selected node)) ↔
      LiveSourceUse data sourceClaim := by
  constructor
  · rintro ⟨node, promoted, claim, path⟩
    refine ⟨lift data selected node, promoted, claim, ?_⟩
    simpa [restricted] using path_lifts data selected path
  · rintro ⟨node, promoted, claim, path⟩
    obtain ⟨member, restrictedPath⟩ := path_restricts data selected selected.finalMem path
    refine ⟨index data selected node member, ?_, ?_, restrictedPath⟩
    · simpa [restricted] using promoted
    · change sourceClaim (lift data selected (index data selected node member))
        (data.object (lift data selected (index data selected node member)))
      rw [lift_index]
      exact claim

end SixBirdsSAU.Framework.TraceRestriction
end
