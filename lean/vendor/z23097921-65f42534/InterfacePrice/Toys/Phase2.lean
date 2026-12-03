import InterfacePrice.Repair.Front
import InterfacePrice.Quote.Completeness
import LessMore.Dynamics.Autonomy

/-!
# InterfacePrice.Toys.Phase2

Exact four-state controls for the deterministic repair front, autonomy by
forgetting, operator-rewrite receipts, and budget-relative unavailability.
-/

namespace InterfacePrice
namespace Toys
namespace Phase2

/-! ## Four-state deterministic obstruction -/

inductive State where
  | s0 | s1 | s2 | s3
  deriving Repr, DecidableEq

inductive FineLabel where
  | a | b | c
  deriving Repr, DecidableEq

inductive StableLabel where
  | left | right
  deriving Repr, DecidableEq

def fineLens : State → FineLabel
  | .s0 => .a
  | .s1 => .a
  | .s2 => .b
  | .s3 => .c

def step : State → State
  | .s0 => .s2
  | .s1 => .s3
  | .s2 => .s0
  | .s3 => .s1

def stableLens : State → StableLabel
  | .s0 => .left
  | .s1 => .left
  | .s2 => .right
  | .s3 => .right

def rewrittenStep : State → State
  | .s0 => .s2
  | .s1 => .s2
  | .s2 => .s0
  | .s3 => .s1

theorem fine_has_split_pair :
    LessMore.HasSplitPair fineLens step fineLens := by
  refine ⟨.s0, .s1, rfl, ?_⟩
  decide

theorem fine_not_lawful :
    ¬ LessMore.LawDescends fineLens step fineLens :=
  LessMore.not_lawDescends_of_hasSplitPair fineLens step fineLens
    fine_has_split_pair

theorem source_repair_lawful :
    LessMore.LawDescends
      (LessMore.sourceRepair fineLens step fineLens) step fineLens :=
  LessMore.source_repair_lawful fineLens step fineLens

theorem target_repair_lawful :
    LessMore.LawDescends fineLens step
      (LessMore.targetRepairMap fineLens step fineLens) :=
  LessMore.target_repair_lawful fineLens step fineLens

theorem stable_coarsens_fine :
    LessMore.Coarsens fineLens stableLens := by
  apply LessMore.kernelRefines_implies_coarsens
  intro x y h
  cases x <;> cases y <;> simp [fineLens, stableLens] at h ⊢

theorem stable_lawful :
    LessMore.LawDescends stableLens step stableLens := by
  apply (LessMore.lawDescends_iff_noSplitPair stableLens step stableLens).2
  intro x y h
  cases x <;> cases y <;> simp [stableLens, step] at h ⊢

theorem stable_macro_nonconstant :
    LessMore.Dynamics.MacroNonconstant step stableLens := by
  refine ⟨.s0, .s2, ?_⟩
  decide

/-- IPC-03: the exact Paper-1 autonomy-by-forgetting witness. -/
theorem IPC_03_autonomy_by_forgetting_versus_distinction_retention :
    LessMore.Dynamics.AutonomyByForgetting
      step fineLens stableLens := by
  exact LessMore.Dynamics.autonomy_of_genuine_merge
    step fineLens stableLens
    stable_coarsens_fine fine_not_lawful stable_lawful
    stable_macro_nonconstant
    .s2 .s3 rfl (by decide)

theorem rewritten_operator_lawful :
    LessMore.LawDescends fineLens rewrittenStep fineLens := by
  apply (LessMore.lawDescends_iff_noSplitPair
    fineLens rewrittenStep fineLens).2
  intro x y h
  cases x <;> cases y <;> simp [fineLens, rewrittenStep] at h ⊢

def rewriteReceipt : OperatorRewriteReceipt State :=
  { receiptId := "IP-PHASE2-REWRITE-RECEIPT"
    sourcePackageId := "four-state-original-package"
    targetPackageId := "four-state-q-stable-rewrite"
    sourceId := "declared-operator-engineer"
    bridgeId := "single-state-rewrite-bridge"
    auditId := "exact-q-stability-audit"
    originalOperator := step
    rewrittenOperator := rewrittenStep
    changedStates := [.s1]
    historicalPurchaseRequired := true
    nonclaims := [
      "operator rewrite is not an interface-only repair",
      "structural cost is not the complete historical price"
    ] }

theorem rewriteReceipt_wellFormed : rewriteReceipt.WellFormed := by
  simp [rewriteReceipt, OperatorRewriteReceipt.WellFormed, nonblank]

def receiptedRewrite : ReceiptedOperatorRewrite fineLens :=
  { receipt := rewriteReceipt
    receiptWellFormed := rewriteReceipt_wellFormed
    rewrittenLawful := rewritten_operator_lawful }

theorem operator_rewrite_requires_historical_purchase :
    rewriteReceipt.historicalPurchaseRequired = true :=
  OperatorRewriteReceipt.wellFormed_carries_historical_purchase
    rewriteReceipt rewriteReceipt_wellFormed

/-! ## Four-route structural repair front -/

inductive RepairRoute where
  | sourceRefinement
  | stableCoarsening
  | targetCoarsening
  | operatorRewrite
  deriving Repr, DecidableEq

def routeCost : RepairRoute → InterfaceCostProfile
  | .sourceRefinement => fun axis =>
      match axis with
      | .finalReachedWidth => 4
      | .observationHorizon => 1
      | .protocolRounds => 1
      | _ => 0
  | .stableCoarsening => fun axis =>
      match axis with
      | .finalReachedWidth => 2
      | .distinctionLoss => 4
      | .protocolRounds => 1
      | _ => 0
  | .targetCoarsening => fun axis =>
      match axis with
      | .finalReachedWidth => 3
      | .residualDebt => 4
      | .protocolRounds => 1
      | _ => 0
  | .operatorRewrite => fun axis =>
      match axis with
      | .finalReachedWidth => 3
      | .protocolRounds => 2
      | _ => 0

def exactRepairRoutes : List RepairRoute :=
  [.sourceRefinement, .stableCoarsening, .targetCoarsening, .operatorRewrite]

def exactRepairFeasible (_ : RepairRoute) : Prop := True

theorem source_stable_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .sourceRefinement) (routeCost .stableCoarsening) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 2 := by
      simpa [routeCost] using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((4 : Nat) ≤ 2)) hbad
  · intro h
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [routeCost] using h InterfaceCostAxis.distinctionLoss
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad

theorem source_target_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .sourceRefinement) (routeCost .targetCoarsening) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 3 := by
      simpa [routeCost] using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((4 : Nat) ≤ 3)) hbad
  · intro h
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [routeCost] using h InterfaceCostAxis.residualDebt
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad

theorem source_rewrite_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .sourceRefinement) (routeCost .operatorRewrite) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 3 := by
      simpa [routeCost] using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((4 : Nat) ≤ 3)) hbad
  · intro h
    have hbad : (2 : Nat) ≤ 1 := by
      simpa [routeCost] using h InterfaceCostAxis.protocolRounds
    exact (by decide : ¬ ((2 : Nat) ≤ 1)) hbad

theorem stable_target_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .stableCoarsening) (routeCost .targetCoarsening) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [routeCost] using h InterfaceCostAxis.distinctionLoss
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad
  · intro h
    have hbad : (3 : Nat) ≤ 2 := by
      simpa [routeCost] using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((3 : Nat) ≤ 2)) hbad

theorem stable_rewrite_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .stableCoarsening) (routeCost .operatorRewrite) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [routeCost] using h InterfaceCostAxis.distinctionLoss
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad
  · intro h
    have hbad : (3 : Nat) ≤ 2 := by
      simpa [routeCost] using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((3 : Nat) ≤ 2)) hbad

theorem target_rewrite_incomparable :
    InterfaceCostProfile.Incomparable
      (routeCost .targetCoarsening) (routeCost .operatorRewrite) := by
  constructor
  · intro h
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [routeCost] using h InterfaceCostAxis.residualDebt
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad
  · intro h
    have hbad : (2 : Nat) ≤ 1 := by
      simpa [routeCost] using h InterfaceCostAxis.protocolRounds
    exact (by decide : ¬ ((2 : Nat) ≤ 1)) hbad

private theorem source_is_pareto :
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
      .sourceRefinement := by
  refine ⟨by simp [exactRepairRoutes], trivial, ?_⟩
  intro other hMem _ hDom
  simp [exactRepairRoutes] at hMem
  rcases hMem with hEq | hEq | hEq | hEq
  · subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl _ hDom
  · subst other
    exact source_stable_incomparable.2 hDom.1
  · subst other
    exact source_target_incomparable.2 hDom.1
  · subst other
    exact source_rewrite_incomparable.2 hDom.1

private theorem stable_is_pareto :
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
      .stableCoarsening := by
  refine ⟨by simp [exactRepairRoutes], trivial, ?_⟩
  intro other hMem _ hDom
  simp [exactRepairRoutes] at hMem
  rcases hMem with hEq | hEq | hEq | hEq
  · subst other
    exact source_stable_incomparable.1 hDom.1
  · subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl _ hDom
  · subst other
    exact stable_target_incomparable.2 hDom.1
  · subst other
    exact stable_rewrite_incomparable.2 hDom.1

private theorem target_is_pareto :
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
      .targetCoarsening := by
  refine ⟨by simp [exactRepairRoutes], trivial, ?_⟩
  intro other hMem _ hDom
  simp [exactRepairRoutes] at hMem
  rcases hMem with hEq | hEq | hEq | hEq
  · subst other
    exact source_target_incomparable.1 hDom.1
  · subst other
    exact stable_target_incomparable.1 hDom.1
  · subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl _ hDom
  · subst other
    exact target_rewrite_incomparable.2 hDom.1

private theorem rewrite_is_pareto :
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
      .operatorRewrite := by
  refine ⟨by simp [exactRepairRoutes], trivial, ?_⟩
  intro other hMem _ hDom
  simp [exactRepairRoutes] at hMem
  rcases hMem with hEq | hEq | hEq | hEq
  · subst other
    exact source_rewrite_incomparable.1 hDom.1
  · subst other
    exact stable_rewrite_incomparable.1 hDom.1
  · subst other
    exact target_rewrite_incomparable.1 hDom.1
  · subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl _ hDom

/-- IPC-02: source refinement and target coarsening occur in one exact
incomparable front; the stable-coarsening and rewrite routes are also minimal. -/
theorem IPC_02_incomparable_exact_repair_front :
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
        .sourceRefinement ∧
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
        .stableCoarsening ∧
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
        .targetCoarsening ∧
    ParetoMinimalIn routeCost exactRepairFeasible exactRepairRoutes
        .operatorRewrite ∧
    InterfaceCostProfile.Incomparable
      (routeCost .sourceRefinement) (routeCost .targetCoarsening) :=
  ⟨source_is_pareto, stable_is_pareto, target_is_pareto,
    rewrite_is_pareto, source_target_incomparable⟩


/-! ## Proof-bearing completeness for the frozen five-move universe -/

inductive Phase2SemanticMove where
  | sourceRefinement
  | stableCoarsening
  | targetCoarsening
  | operatorRewrite
  | identityNoChange
  deriving Repr, DecidableEq

def phase2SemanticUniverse : CandidateUniverse Phase2SemanticMove :=
  { universeId := "IP-CF3-four-state-five-move-universe"
    SemanticallyAdmissible := fun _ => True }

def phase2DeclaredSemanticCatalog : List Phase2SemanticMove :=
  [ .sourceRefinement,
    .stableCoarsening,
    .targetCoarsening,
    .operatorRewrite,
    .identityNoChange ]

def phase2CandidateCompletenessCertificate :
    CandidateCompletenessCertificate
      phase2SemanticUniverse phase2DeclaredSemanticCatalog :=
  { certificateId := "IPC-PHASE2-COMPLETE-01"
    all_semantic_listed := by
      intro candidate _
      cases candidate <;> simp [phase2DeclaredSemanticCatalog] }

theorem phase2_frozen_move_universe_is_complete :
    ∀ candidate,
      phase2SemanticUniverse.SemanticallyAdmissible candidate →
      candidate ∈ phase2DeclaredSemanticCatalog :=
  phase2CandidateCompletenessCertificate.all_semantic_listed

/-! ## Budget-relative unavailability -/

def frozenBudget : InterfaceBudget := fun axis =>
  match axis with
  | .finalReachedWidth => 3
  | .protocolRounds => 1
  | _ => 0

def RouteFitsFrozenBudget (route : RepairRoute) : Prop :=
  (routeCost route).Dominates frozenBudget

theorem no_exact_route_fits_frozen_budget :
    ∀ route, route ∈ exactRepairRoutes → ¬ RouteFitsFrozenBudget route := by
  intro route hMem hFits
  simp [exactRepairRoutes] at hMem
  rcases hMem with hEq | hEq | hEq | hEq
  · subst route
    have hbad : (1 : Nat) ≤ 0 := by
      simpa [RouteFitsFrozenBudget, routeCost, frozenBudget] using
        hFits InterfaceCostAxis.observationHorizon
    exact (by decide : ¬ ((1 : Nat) ≤ 0)) hbad
  · subst route
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [RouteFitsFrozenBudget, routeCost, frozenBudget] using
        hFits InterfaceCostAxis.distinctionLoss
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad
  · subst route
    have hbad : (4 : Nat) ≤ 0 := by
      simpa [RouteFitsFrozenBudget, routeCost, frozenBudget] using
        hFits InterfaceCostAxis.residualDebt
    exact (by decide : ¬ ((4 : Nat) ≤ 0)) hbad
  · subst route
    have hbad : (2 : Nat) ≤ 1 := by
      simpa [RouteFitsFrozenBudget, routeCost, frozenBudget] using
        hFits InterfaceCostAxis.protocolRounds
    exact (by decide : ¬ ((2 : Nat) ≤ 1)) hbad

/-- IPC-04: exact repair exists globally, but none of the four lawful routes
lies inside the frozen structural budget. -/
theorem IPC_04_global_repair_exists_but_not_under_frozen_budget :
    (∃ route, route ∈ exactRepairRoutes) ∧
    (∀ route, route ∈ exactRepairRoutes → ¬ RouteFitsFrozenBudget route) := by
  exact ⟨⟨.sourceRefinement, by simp [exactRepairRoutes]⟩,
    no_exact_route_fits_frozen_budget⟩

/-! ## A family-level instance of the generic IP-T2 theorem -/

def phase2Scope : ScopeContract :=
  { scopeId := "phase2-discrete-repair-witness"
    carrierScope := "four-state exact deterministic obstruction"
    fixedCoordinates := ["carrier", "step", "target readout"]
    varyingCoordinates := ["source interface"]
    quantifierRegime := .allSameFiberPairs
    metricOrAdapter := "exact reached factorization" }

def phase2Goal : GoalContract :=
  { goalId := "IP-G1-PHASE2"
    name := "Exact deterministic descent in the four-state witness"
    kind := .exactDeterministicDescent
    scope := phase2Scope
    targetAudit := "lawful exact descent"
    sourceOwner := "P1/P3/InterfacePrice"
    formalGrade := .kernelVerified }

def discreteCandidate : InterfaceCandidate Bool :=
  { candidateId := "source-history-refinement"
    moveKind := .sourceHistoryRefinement
    targetPackage := true
    cost := routeCost .sourceRefinement
    sourceReceiptId := "P1-LDML-T4-source-repair" }

def discreteWitnessFamily : CandidateFamilyContract Bool :=
  { familyId := "IP-CF3-DISCRETE-WITNESS"
    goalContract := phase2Goal
    goalPredicate := fun target => target = true
    admissible := fun _ => True
    candidates := [discreteCandidate]
    costEquivalenceId := "eight-axis-exact-equality"
    completenessStatus := .notClaimedComplete }

theorem discreteCandidate_feasible :
    discreteWitnessFamily.Feasible discreteCandidate := by
  exact ⟨by simp [discreteWitnessFamily, discreteCandidate], trivial, rfl⟩

theorem discreteWitnessFamily_unavailable_at_frozen_budget :
    BudgetRelativeUnavailable discreteWitnessFamily frozenBudget := by
  intro h
  rcases h with ⟨candidate, hFeasible, hFits⟩
  have hEq : candidate = discreteCandidate := by
    simpa [discreteWitnessFamily] using hFeasible.1
  subst candidate
  have hbad : (1 : Nat) ≤ 0 := by
    simpa [BudgetFeasible, discreteCandidate, routeCost, frozenBudget] using
      hFits InterfaceCostAxis.observationHorizon
  exact (by decide : ¬ ((1 : Nat) ≤ 0)) hbad

theorem phase2_generic_IP_T2_instance :
    Nonempty (StructuralInterfaceQuote discreteWitnessFamily) ∧
    GlobalRepairAvailable discreteWitnessFamily ∧
    BudgetRelativeUnavailable discreteWitnessFamily frozenBudget :=
  IP_T2_exact_repair_front_and_budget_relative_availability
    discreteWitnessFamily frozenBudget discreteCandidate
    discreteCandidate_feasible
    discreteWitnessFamily_unavailable_at_frozen_budget

end Phase2
end Toys
end InterfacePrice
