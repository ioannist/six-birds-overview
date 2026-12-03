import ResourceAccessibility.Accessibility.NormalForm
import ResourceAccessibility.Semantic.SplitPair
import ResourceAccessibility.Language.AffineBool
import ResourceAccessibility.Language.DecisionTree
import ResourceAccessibility.Cost.Recovery

namespace ResourceAccessibility.Toys

open ResourceAccessibility.Semantic
open ResourceAccessibility.Accessibility

private def accessibleOutcome : AccessibilityOutcome where
  semantic := .accessible
  language := .accessible
  budget := .accessible
  verification := .accessible
  completeness := .accessible
  realization := .accessible

private def affineClaim : AccessibilityClaim where
  claimId := "normal-form-affine"
  problemId := "bool2-and"
  currentResultId := "and-truth-table"
  outcome := accessibleOutcome
  languageId := "affine-bool2"
  budgetId := "unbounded-phase1"
  verificationTarget := .wholeProgram
  completenessStatus := .certifiedIncomplete
  realizationId := "none"
  oracleId := "unit"
  sourceIds := ["Paper1", "RGA-Phase1"]
  history := ["affine-language-declared"]

private def treeClaim : AccessibilityClaim where
  claimId := "normal-form-tree"
  problemId := "bool2-and"
  currentResultId := "and-truth-table"
  outcome := accessibleOutcome
  languageId := "decision-tree-bool2"
  budgetId := "unbounded-phase1"
  verificationTarget := .wholeProgram
  completenessStatus := .certifiedComplete
  realizationId := "none"
  oracleId := "unit"
  sourceIds := ["Paper1", "RGA-Phase1"]
  history := ["affine-language-declared", "decision-tree-repair-added"]

theorem normalForm_same_current_view : currentView affineClaim = currentView treeClaim := by
  rfl

theorem normalForm_different_language : affineClaim.languageId ≠ treeClaim.languageId := by
  decide

theorem current_view_does_not_determine_language :
    ¬ FieldFactorsThrough currentView (fun c : AccessibilityClaim => c.languageId) := by
  exact not_fieldFactorsThrough_of_collision currentView
    (fun c : AccessibilityClaim => c.languageId)
    normalForm_same_current_view normalForm_different_language

/-- RGA-T0: the typed claim exists and its current semantic view does not
reconstruct the hidden language coordinate. -/
theorem RGA_T0_typed_accessibility_normal_form_and_nonreflection :
    ¬ FieldFactorsThrough currentView (fun c : AccessibilityClaim => c.languageId) :=
  current_view_does_not_determine_language

/-- RGA-C01: two microstates hidden behind Unit form a split pair. -/
def hiddenBoolProblem : DescentProblem Bool Unit Bool where
  publicLens := fun _ => ()
  target := fun b => b

theorem hiddenBool_split : SplitPair hiddenBoolProblem false true := by
  exact ⟨rfl, by decide⟩

theorem hiddenBool_no_factor : ¬ Factors hiddenBoolProblem := by
  exact not_factors_of_splitPair hiddenBoolProblem hiddenBool_split

/-- Identity public input with Boolean AND as target. -/
def andProblem : DescentProblem (Bool × Bool) (Bool × Bool) Bool where
  publicLens := fun x => x
  target := fun x => x.1 && x.2

def andFactor : PublicFactor andProblem := fun q => q.val.1 && q.val.2

theorem andFactor_correct : Correct andProblem andFactor := by
  intro x
  rfl

theorem andProblem_factors : Factors andProblem := ⟨andFactor, andFactor_correct⟩

/-- RGA-C03: AND semantically factors but is not in the affine XOR language. -/
theorem and_not_affine (p : Language.AffineBool.Code) :
    ¬ (∀ x, Language.AffineBool.eval p x = andProblem.target x) := by
  exact Language.AffineBool.no_affine_code_computes_and p

/-- The decision-tree evaluator specialized to the reached identity interface. -/
def reachedAndTreeModel :
    Language.ExecutableModel (Reached andProblem) Bool Unit where
  Code := Language.DecisionTree.Tree Language.DecisionTree.Bit2 Bool
  Trace := Language.EvaluationTrace Language.DecisionTree.Bit2
  eval := fun _ tree q => some
    (Language.DecisionTree.Tree.eval (Language.DecisionTree.read2 q.val) tree,
      ⟨Language.DecisionTree.Tree.trace (Language.DecisionTree.read2 q.val) tree⟩)
  codeSize := Language.DecisionTree.Tree.size
  onlineTime := fun tr => tr.events.length
  workspace := fun tr => tr.events.length
  inputQueries := fun tr => tr.events.length
  oracleQueries := fun _ => 0
  protocolRounds := fun tr => tr.events.length
  setupTime := fun _ => 0
  storage := Language.DecisionTree.Tree.size
  maintenance := fun _ => 0

private def canonicalReached (x : Bool × Bool) : Reached andProblem :=
  ⟨x, ⟨x, rfl⟩⟩

private def liftReachedFactor (f : PublicFactor andProblem) (x : Bool × Bool) : Bool :=
  f (canonicalReached x)

private def completeTreeProfile : ResourceProfile where
  descriptionSize := 7
  onlineTime := 2
  workspace := 2
  inputQueries := 2
  oracleQueries := 0
  setupTime := 0
  storage := 7
  verificationTime := 0
  maintenance := 0
  protocolRounds := 2

private def completeTreeDenotation (f : PublicFactor andProblem) :
    Language.ExecutableModel.ProgramDenotation reachedAndTreeModel ()
      (Language.DecisionTree.ofBool2Function (liftReachedFactor f)) where
  function := f
  trace := fun q =>
    ⟨Language.DecisionTree.Tree.trace (Language.DecisionTree.read2 q.val)
      (Language.DecisionTree.ofBool2Function (liftReachedFactor f))⟩
  evaluates := by
    intro q
    have hcanon : canonicalReached q.val = q := by
      apply Subtype.ext
      rfl
    have heval := Language.DecisionTree.eval_ofBool2Function
      (liftReachedFactor f) q.val
    change some
      (Language.DecisionTree.Tree.eval (Language.DecisionTree.read2 q.val)
        (Language.DecisionTree.ofBool2Function (liftReachedFactor f)), _) =
      some (f q, _)
    rw [heval]
    rw [show liftReachedFactor f q.val = f q by simp [liftReachedFactor, hcanon]]

private def completeTreeBound (f : PublicFactor andProblem) :
    Language.ExecutableModel.ProgramResourceBound reachedAndTreeModel ()
      (Language.DecisionTree.ofBool2Function (liftReachedFactor f))
      (completeTreeDenotation f) where
  profile := completeTreeProfile
  covers := by
    intro q
    rcases q with ⟨⟨a, b⟩, _⟩
    cases a <;> cases b <;>
      simpa [Language.ExecutableModel.traceProfile, reachedAndTreeModel,
        completeTreeDenotation, Language.DecisionTree.ofBool2Function,
        Language.DecisionTree.Tree.trace, Language.DecisionTree.Tree.size,
        Language.DecisionTree.read2] using
          ResourceProfile.le_refl completeTreeProfile

/-- The two-bit decision-tree model satisfies the explicit Phase-1 finite-cost
functional-completeness contract on the identity descent problem. -/
theorem andProblem_decisionTree_finite_complete :
    Language.FiniteCostFunctionalCompleteness andProblem reachedAndTreeModel () := by
  intro f hf
  let code := Language.DecisionTree.ofBool2Function (liftReachedFactor f)
  let run : Language.FiniteCostRun reachedAndTreeModel () code :=
    { denotation := completeTreeDenotation f
      bound := completeTreeBound f }
  let impl : Language.DescentImplementation andProblem reachedAndTreeModel () :=
    { code := code
      run := run
      correct := hf }
  exact ⟨impl, rfl⟩

/-- RGA-C04: a five-node decision tree repairs the language failure. -/
theorem and_decision_tree_correct (x : Bool × Bool) :
    Language.DecisionTree.Tree.eval (Language.DecisionTree.read2 x)
      Language.DecisionTree.andTree = andProblem.target x := by
  exact Language.DecisionTree.andTree_correct x

/-- RGA-T1: the complete reached semantic normal form. -/
theorem toy_RGA_T1_reached_semantic_factorization_normal_form {X Q Y : Type}
    (p : DescentProblem X Q Y) :
    Factors p ↔ FiberConstant p ∧ ¬ HasSplitPair p := by
  constructor
  · intro h
    exact ⟨(factors_iff_fiberConstant p).1 h, (factors_iff_not_hasSplitPair p).1 h⟩
  · rintro ⟨hconstant, _⟩
    exact (factors_iff_fiberConstant p).2 hconstant

/-- The three Phase-1 infinite/failure explanations are definitionally distinct. -/
theorem typed_failure_reasons_distinct :
    AccessFailureKind.noSemanticFactor ≠ AccessFailureKind.noCodeInLanguage ∧
    AccessFailureKind.noCodeInLanguage ≠ AccessFailureKind.overBudget ∧
    AccessFailureKind.noSemanticFactor ≠ AccessFailureKind.overBudget := by
  decide

end ResourceAccessibility.Toys
