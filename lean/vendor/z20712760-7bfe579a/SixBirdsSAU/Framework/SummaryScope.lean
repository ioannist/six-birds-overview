import SixBirdsSAU.Framework.DeclaredInstrumentJudgment
import Mathlib.Data.List.Basic

/-!
A lossy observation can be exact for a selected quantity while failing to
reconstruct the whole original state. The raw request fixes that quantity and
the declared readout separately. The additional source policy below is bound
to the original context, states, used sources, structure and answer. It checks
the supplied finite use ledger; completeness for all external source uses is
an additional recognition obligation, not a conclusion of this construction.
-/
noncomputable section
namespace SixBirdsSAU.Framework.SummaryScope

structure Request (State : Type u) where
  Summary : Type v
  Output : Type w
  summarize : State → Summary
  requested : State → Output
  readout : Option (Summary → Output)

variable {State : Type u} (Q : Request State)

def Request.Exact {State : Type u} (Q : Request State) : Prop :=
  ∃ r, Q.readout = some r ∧ ∀ x, r (Q.summarize x) = Q.requested x

def Request.Split {State : Type u} (Q : Request State) (x y : State) : Prop :=
  Q.summarize x = Q.summarize y ∧ Q.requested x ≠ Q.requested y

inductive Intent where
  | summary
  | exact
  deriving DecidableEq, Repr

def Request.Licensed {State : Type u} (Q : Request State) : Intent → Prop
  | .summary => True
  | .exact => Q.Exact

theorem exact_preserves_fibers (checked : Q.Exact) (x y : State)
    (same : Q.summarize x = Q.summarize y) : Q.requested x = Q.requested y := by
  obtain ⟨r, _, returns⟩ := checked
  rw [← returns x, same, returns y]

theorem split_blocks_exact (x y : State) (split : Q.Split x y) : ¬ Q.Exact :=
  fun checked => split.2 (exact_preserves_fibers Q checked x y split.1)

theorem missing_readout_blocks (missing : Q.readout = none) : ¬ Q.Exact := by
  rintro ⟨r, declared, _⟩
  rw [missing] at declared
  cases declared

theorem wrong_readout_blocks (r : Q.Summary → Q.Output) (declared : Q.readout = some r)
    (x : State) (wrong : r (Q.summarize x) ≠ Q.requested x) : ¬ Q.Exact := by
  rintro ⟨other, declaredOther, returns⟩
  have same : r = other := Option.some.inj (declared.symm.trans declaredOther)
  subst other
  exact wrong (returns x)

inductive Fault where
  | missingReadout
  | incorrectReadout
  deriving DecidableEq, Repr

def Request.Failed {State : Type u} (Q : Request State) : Fault → Prop
  | .missingReadout => Q.readout = none
  | .incorrectReadout => ∃ r, Q.readout = some r ∧ ∃ x, r (Q.summarize x) ≠ Q.requested x

def faults : List Fault := by
  classical
  exact [.missingReadout, .incorrectReadout].filter (fun f => decide (Q.Failed f))

theorem mem_faults (f : Fault) : f ∈ faults Q ↔ Q.Failed f := by
  classical
  cases f <;> simp [faults]

theorem faults_empty_iff : faults Q = [] ↔ Q.Exact := by
  classical
  constructor
  · intro empty
    have none (f : Fault) : ¬ Q.Failed f := by
      intro bad
      have used := (mem_faults Q f).mpr bad
      rw [empty] at used
      exact List.not_mem_nil used
    cases declared : Q.readout with
    | none => exact False.elim (none .missingReadout declared)
    | some r =>
      refine ⟨r, declared, ?_⟩
      intro x
      exact Classical.byContradiction (fun bad => none .incorrectReadout ⟨r, declared, x, bad⟩)
  · rintro ⟨r, declared, returns⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f used
    have bad := (mem_faults Q f).mp used
    cases f with
    | missingReadout =>
      change Q.readout = none at bad
      rw [declared] at bad
      cases bad
    | incorrectReadout =>
      obtain ⟨other, declaredOther, x, wrong⟩ := bad
      have same : other = r := Option.some.inj (declaredOther.symm.trans declared)
      subst other
      exact wrong (returns x)

def scopeFaults (intent : Intent) : List Fault :=
  match intent with
  | .summary => []
  | .exact => faults Q

theorem summary_has_no_exact_scope_faults : scopeFaults Q .summary = [] := rfl

theorem exact_scope_empty_iff : scopeFaults Q .exact = [] ↔ Q.Exact := faults_empty_iff Q

/-- A total readout needs a value outside the observation image. A seed in the
actual readout type is the precise extra condition, including empty carriers. -/
def recoverOnImage {X : Type u} {S : Type v} {Y : Type w}
    (q : X → S) (f : X → Y) (seed : S → Y) : S → Y := by
  classical
  exact fun s => if h : ∃ x, q x = s then f (Classical.choose h) else seed s

theorem recover_on_image_returns {X : Type u} {S : Type v} {Y : Type w}
    (q : X → S) (f : X → Y) (seed : S → Y)
    (compatible : ∀ x y, q x = q y → f x = f y) (x : X) :
    recoverOnImage q f seed (q x) = f x := by
  classical
  have image : ∃ y, q y = q x := ⟨x, rfl⟩
  rw [recoverOnImage, dif_pos image]
  exact compatible (Classical.choose image) x (Classical.choose_spec image)

theorem recovery_exists_iff {X : Type u} {S : Type v} {Y : Type w}
    (q : X → S) (f : X → Y) :
    (∃ r : S → Y, ∀ x, r (q x) = f x) ↔
      (∀ x y, q x = q y → f x = f y) ∧ Nonempty (S → Y) := by
  constructor
  · rintro ⟨r, returns⟩
    refine ⟨?_, ⟨r⟩⟩
    intro x y same
    rw [← returns x, same, returns y]
  · rintro ⟨compatible, ⟨seed⟩⟩
    exact ⟨recoverOnImage q f seed, recover_on_image_returns q f seed compatible⟩

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

structure Entry where
  source : B.Source
  request : Request B.State
  intent : Intent

variable (records : List (Entry B))

/-- Only actually used original sources activate their recorded requests.
Every active request still ranges over all original states, not sampled states. -/
def ScopesPass : Prop := ∀ entry ∈ records, B.usedSources U a entry.source →
  entry.request.Licensed entry.intent

/-- Finite actual use records retain their own identity and readout fault.
Repeated records do not change membership or the empty-defect boundary. -/
def violations : List (Entry B × Fault) := by
  classical
  exact records.flatMap fun entry => if B.usedSources U a entry.source
    then (scopeFaults entry.request entry.intent).map (fun fault => (entry, fault)) else []

theorem mem_violations (entry : Entry B) (fault : Fault) :
    (entry, fault) ∈ violations B U a records ↔
      entry ∈ records ∧ B.usedSources U a entry.source ∧
        fault ∈ scopeFaults entry.request entry.intent := by
  classical
  simp [violations, List.mem_flatMap, List.mem_map]

theorem scope_faults_empty_iff_licensed (intent : Intent) :
    scopeFaults Q intent = [] ↔ Q.Licensed intent := by
  cases intent with
  | summary => simp [scopeFaults, Request.Licensed]
  | exact => exact faults_empty_iff Q

theorem violations_empty_iff : violations B U a records = [] ↔ ScopesPass B U a records := by
  constructor
  · intro empty entry recorded used
    apply (scope_faults_empty_iff_licensed entry.request entry.intent).mp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro fault bad
    have member := (mem_violations B U a records entry fault).mpr ⟨recorded, used, bad⟩
    rw [empty] at member
    exact List.not_mem_nil member
  · intro checked
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨entry, fault⟩ member
    obtain ⟨recorded, used, bad⟩ := (mem_violations B U a records entry fault).mp member
    have empty := (scope_faults_empty_iff_licensed entry.request entry.intent).mpr
      (checked entry recorded used)
    rw [empty] at bad
    exact List.not_mem_nil bad

/-- Add the explicit summary policy while retaining all pre-existing policies.
No summary request changes the original mathematical problem or certificate. -/
def withPolicy (I : DeclaredInstrumentJudgment.InstrumentFor B) :
    DeclaredInstrumentJudgment.InstrumentFor B :=
  { I with sourcePolicy := fun claim => I.sourcePolicy claim ∧ ScopesPass B U a records }

theorem other_policies_retained (I : DeclaredInstrumentJudgment.InstrumentFor B) :
    (withPolicy B U a records I).vis = I.vis ∧
    (withPolicy B U a records I).theta = I.theta ∧
    (withPolicy B U a records I).bridgePolicy = I.bridgePolicy ∧
    (withPolicy B U a records I).auditPolicy = I.auditPolicy ∧
    (withPolicy B U a records I).nonclaimRegister = I.nonclaimRegister :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checks_iff (I : DeclaredInstrumentJudgment.InstrumentFor B)
    (Γ : DeclaredInstrumentJudgment.Scope B) (claim : InstrumentLicensing.Claim B.Claim) :
    (withPolicy B U a records I).Checks U Γ claim ↔ I.Checks U Γ claim ∧ ScopesPass B U a records := by
  constructor
  · rintro ⟨visible, theta, bridge, audit, ⟨source, scopes⟩, nonclaim⟩
    exact ⟨⟨visible, theta, bridge, audit, source, nonclaim⟩, scopes⟩
  · rintro ⟨⟨visible, theta, bridge, audit, source, nonclaim⟩, scopes⟩
    exact ⟨visible, theta, bridge, audit, ⟨source, scopes⟩, nonclaim⟩

theorem useful_accepted_iff (I : DeclaredInstrumentJudgment.InstrumentFor B)
    (Γ : DeclaredInstrumentJudgment.Scope B) :
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B (withPolicy B U a records I)
      .useful PaperClaimStatus.accepted ↔
      Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧
        ScopesPass B U a records := by
  constructor
  · intro accepted
    obtain ⟨conclusion, scopes⟩ := (checks_iff B U a records I Γ .useful).mp accepted.1.2.2
    refine ⟨⟨⟨rfl, ?_, conclusion⟩, rfl⟩, scopes⟩
    intro field
    obtain ⟨used, truth, checked⟩ := accepted.1.2.1 field
    exact ⟨used, truth, ((checks_iff B U a records I Γ (.field field)).mp checked).1⟩
  · rintro ⟨accepted, scopes⟩
    refine ⟨⟨rfl, ?_, (checks_iff B U a records I Γ .useful).mpr ⟨accepted.1.2.2, scopes⟩⟩, rfl⟩
    intro field
    obtain ⟨used, truth, checked⟩ := accepted.1.2.1 field
    exact ⟨used, truth, (checks_iff B U a records I Γ (.field field)).mpr ⟨checked, scopes⟩⟩

theorem failed_request_blocks (entry : Entry B) (recorded : entry ∈ records)
    (used : B.usedSources U a entry.source) (failed : ¬ entry.request.Licensed entry.intent)
    (I : DeclaredInstrumentJudgment.InstrumentFor B) (Γ : DeclaredInstrumentJudgment.Scope B) :
    ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B (withPolicy B U a records I)
      .useful PaperClaimStatus.accepted :=
  fun accepted => failed ((useful_accepted_iff B U a records I Γ).mp accepted |>.2 entry recorded used)

end SixBirdsSAU.Framework.SummaryScope
