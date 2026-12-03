import SixBirdsSAU.Framework.Core
import Mathlib.Data.List.Basic

/-!
Scope checks for example evidence, theorem use and local-to-global return.
Raw records contain actual observations, sampled observations, the requested
candidate and an optional declared bridge candidate. Coverage, local checks,
matching observations and target identity are checked separately; no desired
global truth or success flag is stored in a raw record. This is a scope
construction for these evidence uses, not the whole source no-smuggling policy.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ScopeEvidence

structure Task where
  Input : Type u
  Candidate : Type v
  Observation : Type w
  observe : Input → Candidate → Observation
  test : Input → Observation → Prop

variable (T : Task)

def Task.Uniform (c : T.Candidate) : Prop := ∀ i, T.test i (T.observe i c)

structure Samples where
  records : List T.Input
  observed : T.Input → T.Observation

variable (S : Samples T)

def Samples.Checks {T : Task} (S : Samples T) : Prop := ∀ i ∈ S.records, T.test i (S.observed i)

def Samples.Covers {T : Task} (S : Samples T) : Prop := ∀ i, i ∈ S.records

def Samples.Matches {T : Task} (S : Samples T) (c : T.Candidate) : Prop :=
  ∀ i ∈ S.records, T.observe i c = S.observed i

structure Use where
  samples : Samples T
  target : T.Candidate
  bridge : Option T.Candidate

variable (R : Use T)

def Use.Validated {T : Task} (R : Use T) : Prop :=
  R.samples.Checks ∧ R.samples.Covers ∧
    ∃ c, R.bridge = some c ∧ c = R.target ∧ R.samples.Matches c

/-- Intent is an evidence-use class, not a claim or promotion status family. -/
inductive Intent where
  | example
  | theoremUse
  deriving DecidableEq, Repr

def Use.Licensed {T : Task} (R : Use T) : Intent → Prop
  | .example => R.samples.Checks
  | .theoremUse => R.Validated

theorem matched_cover_returns (checks : S.Checks) (cover : S.Covers)
    (c : T.Candidate) (matching : S.Matches c) : T.Uniform c := by
  intro i
  rw [matching i (cover i)]
  exact checks i (cover i)

theorem validated_returns_original (validated : R.Validated) : T.Uniform R.target := by
  obtain ⟨checks, cover, c, _, same, matching⟩ := validated
  have returned := matched_cover_returns T R.samples checks cover c matching
  rw [same] at returned
  exact returned

/-- The bridge supplies the same candidate actually requested; existentially
finding some other passing candidate is insufficient for this return. -/
theorem declared_target_identity (validated : R.Validated) : R.bridge = some R.target := by
  obtain ⟨_, _, c, declared, rfl, _⟩ := validated
  exact declared

theorem wrong_target_blocks (c : T.Candidate) (declared : R.bridge = some c)
    (different : c ≠ R.target) : ¬ R.Validated := by
  intro validated
  have equal : c = R.target := Option.some.inj (declared.symm.trans (declared_target_identity T R validated))
  exact different equal

theorem false_target_blocks (falseTarget : ¬ T.Uniform R.target) : ¬ R.Validated :=
  fun validated => falseTarget (validated_returns_original T R validated)

theorem missing_bridge_blocks (missing : R.bridge = none) : ¬ R.Validated := by
  intro validated
  have declared := declared_target_identity T R validated
  rw [missing] at declared
  cases declared

theorem incomplete_cover_blocks (incomplete : ∃ i, i ∉ R.samples.records) : ¬ R.Validated := by
  obtain ⟨i, missing⟩ := incomplete
  exact fun validated => missing (validated.2.1 i)

inductive Fault where
  | localCheck
  | incompleteCoverage
  | missingBridge
  | changedTarget
  | incompatibleBridge
  deriving DecidableEq, Repr

def Use.Failed {T : Task} (R : Use T) : Fault → Prop
  | .localCheck => ∃ i, i ∈ R.samples.records ∧ ¬ T.test i (R.samples.observed i)
  | .incompleteCoverage => ∃ i, i ∉ R.samples.records
  | .missingBridge => R.bridge = none
  | .changedTarget => ∃ c, R.bridge = some c ∧ c ≠ R.target
  | .incompatibleBridge => ∃ c, R.bridge = some c ∧
      ∃ i, i ∈ R.samples.records ∧ T.observe i c ≠ R.samples.observed i

def faults : List Fault := by
  classical
  exact [.localCheck, .incompleteCoverage, .missingBridge, .changedTarget, .incompatibleBridge].filter
    (fun fault => decide (R.Failed fault))

theorem mem_faults (fault : Fault) : fault ∈ faults T R ↔ R.Failed fault := by
  classical
  cases fault <;> simp [faults]

theorem no_faults_iff_validated : (∀ fault, ¬ R.Failed fault) ↔ R.Validated := by
  classical
  constructor
  · intro none
    have checks : R.samples.Checks := by
      intro i used
      exact Classical.byContradiction (fun bad => none .localCheck ⟨i, used, bad⟩)
    have cover : R.samples.Covers := by
      intro i
      exact Classical.byContradiction (fun missing => none .incompleteCoverage ⟨i, missing⟩)
    cases declared : R.bridge with
    | none => exact False.elim (none .missingBridge declared)
    | some c =>
      have same : c = R.target := Classical.byContradiction (fun bad => none .changedTarget ⟨c, declared, bad⟩)
      refine ⟨checks, cover, c, declared, same, ?_⟩
      intro i used
      exact Classical.byContradiction (fun bad => none .incompatibleBridge ⟨c, declared, i, used, bad⟩)
  · rintro ⟨checks, cover, c, declared, same, matching⟩ fault bad
    cases fault with
    | localCheck => obtain ⟨i, used, rejected⟩ := bad; exact rejected (checks i used)
    | incompleteCoverage => obtain ⟨i, missing⟩ := bad; exact missing (cover i)
    | missingBridge =>
      change R.bridge = none at bad
      rw [declared] at bad
      cases bad
    | changedTarget =>
      obtain ⟨other, declaredOther, different⟩ := bad
      have equal : other = c := Option.some.inj (declaredOther.symm.trans declared)
      exact different (equal.trans same)
    | incompatibleBridge =>
      obtain ⟨other, declaredOther, i, used, different⟩ := bad
      have equal : other = c := Option.some.inj (declaredOther.symm.trans declared)
      subst other
      exact different (matching i used)

theorem faults_empty_iff : faults T R = [] ↔ R.Validated := by
  rw [← no_faults_iff_validated T R]
  constructor
  · intro empty fault bad
    have member := (mem_faults T R fault).mpr bad
    rw [empty] at member
    exact List.not_mem_nil member
  · intro none
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro fault member
    exact none fault ((mem_faults T R fault).mp member)

/-- A theorem-use rejection is a source-scope fault, not necessarily a false
mathematical target: a required declared bridge can be absent for a true target. -/
theorem theorem_unlicensed_iff_fault : (¬ R.Licensed .theoremUse) ↔
    ∃ fault, fault ∈ faults T R := by
  classical
  change (¬ R.Validated) ↔ _
  rw [← no_faults_iff_validated T R]
  simp only [not_forall, not_not, mem_faults]

/-- The scope faults are active only when the evidence is used globally.
An example used as an example does not require a global gluing record. Its
individual sample truth is still checked by Licensed example separately. -/
def scopeFaults (intent : Intent) : List Fault :=
  match intent with
  | .example => []
  | .theoremUse => faults T R

theorem example_has_no_global_scope_faults : scopeFaults T R .example = [] := rfl

theorem theorem_scope_empty_iff : scopeFaults T R .theoremUse = [] ↔ R.Validated :=
  faults_empty_iff T R

end SixBirdsSAU.Framework.ScopeEvidence
