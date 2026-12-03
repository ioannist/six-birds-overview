import ParetoGeometry.Adapters.NativeProfiles
import ResourceAccessibility.Language.DecisionTree
import ResourceAccessibility.Language.DirectTable

universe u v w

namespace ParetoGeometry.Adapters.P11Runs
open ResourceAccessibility
open ResourceAccessibility.Language

abbrev Input := Bool × Bool
def target (x : Input) : Bool := x.1 && x.2

def treeDenotation : ExecutableModel.ProgramDenotation DecisionTree.model () DecisionTree.andTree where
  function := fun x => DecisionTree.Tree.eval (DecisionTree.read2 x) DecisionTree.andTree
  trace := fun x => ⟨DecisionTree.Tree.trace (DecisionTree.read2 x) DecisionTree.andTree⟩
  evaluates := fun _ => rfl

def treeBound : ResourceProfile := ⟨5,2,2,2,0,0,5,0,0,2⟩
def treeRun : FiniteCostRun DecisionTree.model () DecisionTree.andTree where
  denotation := treeDenotation
  bound := {
    profile := treeBound
    covers := by
      rintro ⟨a,b⟩
      cases a <;> cases b <;>
        decide }

theorem treeRun_correct (x : Input) : treeRun.denotation.function x = target x :=
  DecisionTree.andTree_correct x

def tablePolicy : DirectTable.AddressPolicy Input Bool where
  serializedSize := fun _ => 12
  setupCost := fun _ => 4
  storageCost := fun _ => 12
  workspaceCost := 2
  inputQueries := 2

def andTable : DirectTable.Code Input Bool := ⟨target⟩
def tableBound : ResourceProfile := ⟨12,1,2,2,0,4,12,0,0,1⟩
def tableRun : FiniteCostRun (DirectTable.model tablePolicy) () andTable where
  denotation := {
    function := target
    trace := fun _ => ()
    evaluates := fun _ => rfl }
  bound := {
    profile := tableBound
    covers := by intro x; exact ResourceProfile.le_refl tableBound }

/-- Four complete input checks are a SEPARATE declared verification policy.
The evaluator's traceProfile verification coordinate is zero. -/
def checkedProfile (p : ResourceProfile) : ResourceProfile := {p with verificationTime := 4}
def treeProfile := checkedProfile treeBound
def tableProfile := checkedProfile tableBound

theorem raw_tree_verification_zero : treeBound.verificationTime = 0 := rfl
theorem raw_table_verification_zero : tableBound.verificationTime = 0 := rfl
theorem checked_tree_verification_four : treeProfile.verificationTime = 4 := rfl

theorem and_profiles_incomparable :
    ¬ operationalOrder.le treeProfile tableProfile ∧
    ¬ operationalOrder.le tableProfile treeProfile := by
  constructor <;> intro h
  · have htime := ((operational_le_iff _ _).1 h) ⟨1,by decide⟩
    change 2 ≤ 1 at htime
    omega
  · have hsize := ((operational_le_iff _ _).1 h) ⟨0,by decide⟩
    change 12 ≤ 5 at hsize
    omega

inductive Candidate where
  | tree | table
  deriving DecidableEq, Repr

def denotation : Candidate → Input → Bool
  | .tree => treeRun.denotation.function
  | .table => tableRun.denotation.function

def context : CandidateContext Candidate ResourceProfile where
  valid := fun _ => True
  defined := fun _ => True
  goal := fun a => ∀ x, denotation a x = target x
  cost := fun | .tree => treeProfile | .table => tableProfile

def catalog : List Candidate := [.tree,.table]
def coverage : CatalogCoverage context.valid catalog where
  sound := by intros; trivial
  complete := by intro a _; cases a <;> simp [catalog]

/-- Goal truth is bound to the two ACTUAL source evaluator runs above, not to
unproved denotation metadata. This theorem covers every candidate. -/
theorem candidate_has_correct_run (a : Candidate) :
    match a with
    | .tree => ∀ x, treeRun.denotation.function x = target x
    | .table => ∀ x, tableRun.denotation.function x = target x := by
  cases a
  · exact treeRun_correct
  · intro x; rfl
theorem candidate_goal_proved (a : Candidate) : context.goal a := by
  cases a
  · exact treeRun_correct
  · intro x; rfl

theorem both_implementations_efficient (a : Candidate) :
    Front.Efficient operationalOrder context catalog a := by
  refine ⟨coverage.complete a True.intro,⟨True.intro,True.intro,candidate_goal_proved a⟩,?_⟩
  intro b _ _ hd
  cases a <;> cases b
  · exact operationalOrder.strict_irrefl _ hd
  · exact and_profiles_incomparable.2 hd.1
  · exact and_profiles_incomparable.1 hd.1
  · exact operationalOrder.strict_irrefl _ hd

end ParetoGeometry.Adapters.P11Runs
