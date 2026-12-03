import SixBirdsSAU.Framework.TypedTraceReplay

/-!
Cut replay with explicit nonlocal audit inputs. Audits can read typed archive
values outside the final dependency cone. Those values require their own
permitted whole-family readers and are retained without executing unused rules.
The graph, rules, interface and any closed-over metadata stay fixed. This is
not a theorem that changing layers or contracting provenance preserves audits.
-/
noncomputable section
namespace SixBirdsSAU.Framework.AuditTraceReplay
open TraceCut TypedTraceReplay
universe u v w

variable {n : Nat} {t : Trace n} (rules : Rules.{u} t)

/-- The actual node values consulted by a declared nonlocal audit. -/
abbrev Ledger := Fin n → Prop

/-- An audit input not recomputed in the active suffix must be read explicitly. -/
def Required (cut : Nat) (ledger : Ledger (n := n)) (node : Fin n) : Prop :=
  CutParent t cut node ∨
    (ledger node ∧ (node.val ≤ cut ∨ ¬ Reach t node t.final))

abbrev AuditValues (ledger : Ledger (n := n)) :=
  (node : {node : Fin n // ledger node}) → rules.Value node.val

def auditValues (ledger : Ledger (n := n)) (values : Values rules) : AuditValues rules ledger :=
  fun node => values node.val

variable {Input : Type v} {LowerInput : Type w}

structure Readers (observe : Input → LowerInput) (original : Input → Values rules)
    (cut : Nat) (ledger : Ledger (n := n)) where
  initial : Values rules
  read : (node : Fin n) → Required (t := t) cut ledger node → LowerInput → rules.Value node

variable (observe : Input → LowerInput) (original : Input → Values rules)

def Readers.Checks {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} {ledger : Ledger (n := n)}
    (raw : Readers rules observe original cut ledger)
    (scope : Scope rules (LowerInput := LowerInput)) : Prop :=
  (∀ node (needed : Required (t := t) cut ledger node),
    scope.readerAllowed node (raw.read node needed)) ∧
  (∀ input node (needed : Required (t := t) cut ledger node),
    raw.read node needed (observe input) = original input node) ∧
  ∀ node, cut < node.val → Reach t node t.final → scope.stepAllowed node (rules.evaluate node)

def Readers.seed {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} {ledger : Ledger (n := n)}
    (raw : Readers rules observe original cut ledger) (input : LowerInput) : Values rules := by
  classical
  exact fun node => if needed : Required (t := t) cut ledger node then raw.read node needed input
    else raw.initial node

def Readers.replay {rules : Rules.{u} t} {observe : Input → LowerInput}
    {original : Input → Values rules} {cut : Nat} {ledger : Ledger (n := n)}
    (raw : Readers rules observe original cut ledger) (input : LowerInput) : Values rules :=
  executeCut rules cut (raw.seed input) n

theorem replay_suffix_exact (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope) (runs : ∀ input, SuffixRun rules cut (original input)) :
    ∀ input node, cut < node.val → Reach t node t.final →
      raw.replay (observe input) node = original input node := by
  classical
  intro input node after ancestor
  apply (suffix_exact rules cut (original input) (raw.replay (observe input))
    (runs input) (execute_cut_run rules cut _) ?_ node after ancestor).symm
  intro parent boundary
  change original input parent = executeCut rules cut (raw.seed (observe input)) n parent
  rw [cut_prefix_retained rules cut _ n parent boundary.1]
  simpa [Readers.seed, Required, boundary] using (checked.2.1 input parent (Or.inl boundary)).symm

theorem replay_archive_exact (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope) (input : Input) (node : Fin n) (recorded : ledger node)
    (retained : node.val ≤ cut ∨ ¬ Reach t node t.final) :
    raw.replay (observe input) node = original input node := by
  classical
  change executeCut rules cut (raw.seed (observe input)) n node = original input node
  have seeded : raw.seed (observe input) node = original input node := by
    simpa [Readers.seed, Required, recorded, retained] using
      checked.2.1 input node (Or.inr ⟨recorded, retained⟩)
  rcases retained with before | unused
  · rw [cut_prefix_retained rules cut _ n node before]
    exact seeded
  · rw [cut_unused_retained rules cut _ n node unused]
    exact seeded

theorem replay_ledger_exact (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope) (runs : ∀ input, SuffixRun rules cut (original input)) :
    ∀ input node, ledger node → raw.replay (observe input) node = original input node := by
  classical
  intro input node recorded
  by_cases before : node.val ≤ cut
  · exact replay_archive_exact rules observe original cut ledger raw scope checked
      input node recorded (Or.inl before)
  · by_cases ancestor : Reach t node t.final
    · exact replay_suffix_exact rules observe original cut ledger raw scope checked runs
        input node (by omega) ancestor
    · exact replay_archive_exact rules observe original cut ledger raw scope checked
        input node recorded (Or.inr ancestor)

/-- Any audit of this entire typed ledger is preserved, including nonlinear
and nonlocal checks. Its original record/metadata arguments are unchanged. -/
theorem replay_audit_exact (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope) (runs : ∀ input, SuffixRun rules cut (original input))
    (audit : AuditValues rules ledger → Prop) :
    ∀ input, audit (auditValues rules ledger (raw.replay (observe input))) ↔
      audit (auditValues rules ledger (original input)) := by
  intro input
  have same : auditValues rules ledger (raw.replay (observe input)) =
      auditValues rules ledger (original input) := by
    funext node
    exact replay_ledger_exact rules observe original cut ledger raw scope checked runs
      input node.val node.property
  rw [same]

theorem replay_final_exact (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (checked : raw.Checks scope) (runs : ∀ input, SuffixRun rules cut (original input))
    (after : cut < t.final.val) :
    ∀ input, raw.replay (observe input) t.final = original input t.final :=
  fun input => replay_suffix_exact rules observe original cut ledger raw scope checked runs
    input t.final after (.refl _)

/-- Audit retention never licenses a reader which the original scope excludes. -/
theorem unlicensed_reader_blocks (cut : Nat) (ledger : Ledger (n := n))
    (raw : Readers rules observe original cut ledger) (scope : Scope rules (LowerInput := LowerInput))
    (node : Fin n) (needed : Required (t := t) cut ledger node)
    (denied : ¬ scope.readerAllowed node (raw.read node needed)) : ¬ raw.Checks scope :=
  fun checked => denied (checked.1 node needed)

/-- A lost distinction in any required archive blocks exact audited replay,
even if that node does not influence the final numerical answer. -/
theorem split_blocks_audit_reader (cut : Nat) (ledger : Ledger (n := n))
    (scope : Scope rules (LowerInput := LowerInput))
    (node : Fin n) (needed : Required (t := t) cut ledger node) (left right : Input)
    (same : observe left = observe right) (different : original left node ≠ original right node) :
    ∀ raw : Readers rules observe original cut ledger, ¬ raw.Checks scope := by
  intro raw checked
  apply different
  calc
    original left node = raw.read node needed (observe left) := (checked.2.1 left node needed).symm
    _ = raw.read node needed (observe right) := congrArg (raw.read node needed) same
    _ = original right node := checked.2.1 right node needed

/-- Audit status has a set-theoretic lower representation exactly when it is
unchanged on every fiber of the original interface. This gives neither a
computable verifier nor permission for one in a declared lower language. -/
theorem audit_descends_iff_fiber_constant (ledger : Ledger (n := n))
    (audit : AuditValues rules ledger → Prop) :
    (∃ verifier : LowerInput → Prop, ∀ input,
      verifier (observe input) ↔ audit (auditValues rules ledger (original input))) ↔
    (∀ left right, observe left = observe right →
      (audit (auditValues rules ledger (original left)) ↔
        audit (auditValues rules ledger (original right)))) := by
  constructor
  · rintro ⟨verifier, represents⟩ left right same
    rw [← represents left, ← represents right, same]
  · intro fiberStable
    refine ⟨fun lower => ∃ input, observe input = lower ∧
      audit (auditValues rules ledger (original input)), ?_⟩
    intro input
    constructor
    · rintro ⟨source, same, passes⟩
      exact (fiberStable source input same).mp passes
    · intro passes
      exact ⟨input, rfl, passes⟩

/-- Different actual audit statuses on one interface fiber exclude even an
arbitrary lower predicate with the same whole-family acceptance status. -/
theorem audit_split_blocks_lower_verifier (ledger : Ledger (n := n))
    (audit : AuditValues rules ledger → Prop) (left right : Input)
    (same : observe left = observe right)
    (passes : audit (auditValues rules ledger (original left)))
    (fails : ¬ audit (auditValues rules ledger (original right))) :
    ¬ ∃ verifier : LowerInput → Prop, ∀ input,
      verifier (observe input) ↔ audit (auditValues rules ledger (original input)) := by
  intro descends
  have fiberStable := (audit_descends_iff_fiber_constant rules observe original ledger audit).mp descends
  exact fails ((fiberStable left right same).mp passes)

end SixBirdsSAU.Framework.AuditTraceReplay
end
