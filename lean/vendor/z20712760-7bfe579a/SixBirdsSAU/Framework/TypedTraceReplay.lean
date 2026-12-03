import SixBirdsSAU.Framework.TraceReplay
import Mathlib.Logic.Function.Basic

/-!
Heterogeneous replay on the original finite dependency graph. Each evaluator
receives only its actual typed parents. Raw cut readers are actual functions
on a fixed original lower observation; their whole-family matching equations
and original permissions are checked before replay. Scalar equality alone does
not establish these equations or preservation of nonlocal provenance audits.
-/
noncomputable section
namespace SixBirdsSAU.Framework.TypedTraceReplay
open TraceCut
universe u v w

structure Rules {n : Nat} (t : Trace n) where
  Value : Fin n → Type u
  evaluate : (node : Fin n) → ((parent : Fin n) → t.edge parent node → Value parent) → Value node

variable {n : Nat} {t : Trace n} (rules : Rules.{u} t)

abbrev Values := (node : Fin n) → rules.Value node

def evaluateAt (node : Fin n) (values : Values rules) : rules.Value node :=
  rules.evaluate node (fun parent _ => values parent)

theorem local_evaluation (node : Fin n) (old replacement : Values rules)
    (parents : ∀ parent, t.edge parent node → old parent = replacement parent) :
    evaluateAt rules node old = evaluateAt rules node replacement := by
  apply congrArg (rules.evaluate node)
  funext parent edge
  exact parents parent edge

def SuffixRun (cut : Nat) (values : Values rules) : Prop :=
  ∀ node, cut < node.val → Reach t node t.final → values node = evaluateAt rules node values

/-- A cut run leaves the original prefix seeds fixed and evaluates only the
final answer’s ancestor suffix. Raw seed data at unused nodes cannot affect it. -/
def executeCut (cut : Nat) (seed : Values rules) (steps : Nat) : Values rules := by
  classical
  exact match steps with
  | 0 => seed
  | k + 1 =>
      let old := executeCut cut seed k
      if inside : k < n then
        if after : cut < k ∧ Reach t ⟨k, inside⟩ t.final then
          let node : Fin n := ⟨k, inside⟩
          Function.update old node (evaluateAt rules node old)
        else old
      else old

theorem cut_step_unchanged (cut : Nat) (seed : Values rules) (k : Nat) (node : Fin n)
    (different : node.val ≠ k) :
    executeCut rules cut seed (k + 1) node = executeCut rules cut seed k node := by
  simp only [executeCut]
  split
  · split
    · rw [Function.update_of_ne (by intro same; exact different (congrArg Fin.val same))]
    · rfl
  · rfl

theorem cut_prefix_retained (cut : Nat) (seed : Values rules) (k : Nat) (node : Fin n)
    (beforeCut : node.val ≤ cut) : executeCut rules cut seed k node = seed node := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [executeCut]
    split
    · split
      · rename_i inside after
        rw [Function.update_of_ne (by
          intro same
          have eq := congrArg Fin.val same
          change node.val = k at eq
          have less := after.1
          omega)]
        exact ih
      · exact ih
    · exact ih

theorem cut_unused_retained (cut : Nat) (seed : Values rules) (k : Nat) (node : Fin n)
    (unused : ¬ Reach t node t.final) : executeCut rules cut seed k node = seed node := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [executeCut]
    split
    · split
      · rename_i inside after
        rw [Function.update_of_ne (by
          intro same
          exact unused (same ▸ after.2))]
        exact ih
      · exact ih
    · exact ih

theorem cut_earlier_retained (cut : Nat) (seed : Values rules) (k j : Nat) (node : Fin n)
    (earlier : node.val < k) (later : k ≤ j) :
    executeCut rules cut seed j node = executeCut rules cut seed k node := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le later
  induction extra with
  | zero => simp
  | succ extra ih =>
    rw [Nat.add_succ, cut_step_unchanged rules cut seed (k + extra) node (by omega)]
    exact ih (by omega)

theorem execute_cut_run (cut : Nat) (seed : Values rules) :
    SuffixRun rules cut (executeCut rules cut seed n) := by
  intro node after ancestor
  have earlier : ∀ parent, t.edge parent node →
      executeCut rules cut seed n parent = executeCut rules cut seed node.val parent := by
    intro parent edge
    exact cut_earlier_retained rules cut seed node.val n parent (t.earlier edge)
      (Nat.le_of_lt node.isLt)
  have atStep : executeCut rules cut seed (node.val + 1) node =
      evaluateAt rules node (executeCut rules cut seed node.val) := by
    simp [executeCut, node.isLt, after, ancestor]
  have completed := cut_earlier_retained rules cut seed (node.val + 1) n node
    (by omega) (Nat.succ_le_of_lt node.isLt)
  rw [completed, atStep]
  exact (local_evaluation rules node _ _ earlier).symm

theorem suffix_exact (cut : Nat) (old replacement : Values rules)
    (oldRun : SuffixRun rules cut old) (newRun : SuffixRun rules cut replacement)
    (boundary : ∀ node, CutParent t cut node → old node = replacement node) :
    ∀ node, cut < node.val → Reach t node t.final → old node = replacement node := by
  intro node after ancestor
  have all : ∀ k, ∀ node : Fin n, node.val = k → cut < node.val →
      Reach t node t.final → old node = replacement node := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro node index after ancestor
      rw [oldRun node after ancestor, newRun node after ancestor]
      apply local_evaluation
      intro parent edge
      by_cases parentAfter : cut < parent.val
      · exact ih parent.val (by have earlier := t.earlier edge; omega) parent rfl parentAfter
          (.step edge ancestor)
      · exact boundary parent ⟨by omega, node, after, edge, ancestor⟩
  exact all node.val node rfl after ancestor

/-- These audits receive the actual typed node and parent data. They can also
close over an unchanged source archive, but cannot silently inspect discarded
non-parent values. General provenance checks need a separate replay law. -/
structure Audit where
  passes : (node : Fin n) → rules.Value node →
    ((parent : Fin n) → t.edge parent node → rules.Value parent) → Prop

def auditAt (audit : Audit rules) (node : Fin n) (values : Values rules) : Prop :=
  audit.passes node (values node) (fun parent _ => values parent)

theorem suffix_audit_exact (audit : Audit rules) (cut : Nat) (old replacement : Values rules)
    (oldRun : SuffixRun rules cut old) (newRun : SuffixRun rules cut replacement)
    (boundary : ∀ node, CutParent t cut node → old node = replacement node) :
    ∀ node, cut < node.val → Reach t node t.final →
      (auditAt rules audit node old ↔ auditAt rules audit node replacement) := by
  intro node after ancestor
  have nodeSame := suffix_exact rules cut old replacement oldRun newRun boundary node after ancestor
  have parentsSame : (fun parent (_ : t.edge parent node) => old parent) =
      (fun parent (_ : t.edge parent node) => replacement parent) := by
    funext parent edge
    by_cases parentAfter : cut < parent.val
    · exact suffix_exact rules cut old replacement oldRun newRun boundary parent parentAfter
        (.step edge ancestor)
    · exact boundary parent ⟨by omega, node, after, edge, ancestor⟩
  unfold auditAt
  rw [nodeSame, parentsSame]

variable {Input : Type v} {LowerInput : Type w}

/-- The original interface and source family are retained. The readers are raw
code on that interface, including possible incorrect or unlicensed code. -/
structure RawReaders (observe : Input → LowerInput) (original : Input → Values rules)
    (cut : Nat) where
  initial : Values rules
  read : (node : Fin n) → CutParent t cut node → LowerInput → rules.Value node

/-- Permissions concern the actual reader and actual original step functions.
Identification with a particular source/native lower instrument is explicit. -/
structure Scope where
  readerAllowed : (node : Fin n) → (LowerInput → rules.Value node) → Prop
  stepAllowed : (node : Fin n) →
    (((parent : Fin n) → t.edge parent node → rules.Value parent) → rules.Value node) → Prop

variable (observe : Input → LowerInput) (original : Input → Values rules)

def RawReaders.Checks {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} (raw : RawReaders rules observe original cut)
    (scope : Scope rules (LowerInput := LowerInput)) : Prop :=
  (∀ node (boundary : CutParent t cut node), scope.readerAllowed node (raw.read node boundary)) ∧
  (∀ input node (boundary : CutParent t cut node),
    raw.read node boundary (observe input) = original input node) ∧
  ∀ node, cut < node.val → Reach t node t.final → scope.stepAllowed node (rules.evaluate node)

def RawReaders.seed {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} (raw : RawReaders rules observe original cut)
    (input : LowerInput) : Values rules := by
  classical
  exact fun node => if boundary : CutParent t cut node then raw.read node boundary input
    else raw.initial node

def RawReaders.replay {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} (raw : RawReaders rules observe original cut)
    (input : LowerInput) : Values rules := executeCut rules cut (raw.seed input) n

theorem replay_exact (cut : Nat) (raw : RawReaders rules observe original cut)
    (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope)
    (runs : ∀ input, SuffixRun rules cut (original input)) :
    ∀ input node, cut < node.val → Reach t node t.final →
      raw.replay (observe input) node = original input node := by
  classical
  intro input node after ancestor
  apply (suffix_exact rules cut (original input) (raw.replay (observe input))
    (runs input) (execute_cut_run rules cut _) ?_ node after ancestor).symm
  intro parent boundary
  change original input parent = executeCut rules cut (raw.seed (observe input)) n parent
  rw [cut_prefix_retained rules cut _ n parent boundary.1]
  simpa [RawReaders.seed, boundary] using (checked.2.1 input parent boundary).symm

theorem replay_final (cut : Nat) (raw : RawReaders rules observe original cut)
    (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope)
    (runs : ∀ input, SuffixRun rules cut (original input)) (after : cut < t.final.val) :
    ∀ input, raw.replay (observe input) t.final = original input t.final :=
  fun input => replay_exact rules observe original cut raw scope checked runs input t.final after (.refl _)

/-- Every argument of the original judgment stays fixed. This covers an
unchanged claim readout from the exact typed final value, not arbitrary
syntax-sensitive judgments about a newly written program. -/
theorem replay_original_judgment (cut : Nat) (raw : RawReaders rules observe original cut)
    (scope : Scope rules (LowerInput := LowerInput)) (checked : raw.Checks scope)
    (runs : ∀ input, SuffixRun rules cut (original input)) (after : cut < t.final.val)
    (ctx : ClaimContext) (gamma : ctx.Gamma) (theory : ctx.Theory)
    (instrument : ctx.Instrument) (read : rules.Value t.final → ctx.Claim)
    (status : PaperClaimStatus) :
    ∀ input, Claims ctx gamma theory instrument (read (raw.replay (observe input) t.final)) status ↔
      Claims ctx gamma theory instrument (read (original input t.final)) status := by
  intro input
  rw [replay_final rules observe original cut raw scope checked runs after input]

/-- An original same-observation split pair blocks every proposed full-value
cut reader, independently of whether its permission flag passes. -/
theorem split_blocks_reader (scope : Scope rules (LowerInput := LowerInput)) (cut : Nat) (node : Fin n)
    (boundary : CutParent t cut node) (left right : Input)
    (same : observe left = observe right) (different : original left node ≠ original right node) :
    ∀ raw : RawReaders rules observe original cut, ¬ raw.Checks scope := by
  intro raw checked
  apply different
  calc
    original left node = raw.read node boundary (observe left) := (checked.2.1 left node boundary).symm
    _ = raw.read node boundary (observe right) := congrArg (raw.read node boundary) same
    _ = original right node := checked.2.1 right node boundary

end SixBirdsSAU.Framework.TypedTraceReplay
end
