import SixBirdsSAU.Framework.SummaryScope
import SixBirdsSAU.Framework.ScopeEvidence
import SixBirdsSAU.Framework.SourcePolicyExtension

/-!
Identified original source uses are independent of submitted audit records.
A protocol supplies a declared original use table, active-use relation, finite
support and its component law to the original used-source predicate. Raw
records must cover each active identity and match its whole descriptor before
its derived scope checks can count. No final licensing or success proof is
stored in the protocol or raw records. Source recognition and completeness of
the original use table relative to external evidence remain explicit inputs;
this is not the whole six-kind source no-smuggling policy.
-/
noncomputable section
namespace SixBirdsSAU.Framework.SourceUseIdentity
variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

structure EvidenceEntry where
  source : B.Source
  task : ScopeEvidence.Task
  use : ScopeEvidence.Use task
  intent : ScopeEvidence.Intent

inductive Payload where
  | summary (entry : SummaryScope.Entry B)
  | evidence (entry : EvidenceEntry B)

def Payload.source {B : RepresentationContext P p} : Payload B → B.Source
  | .summary entry => entry.source
  | .evidence entry => entry.source

def Payload.Licensed {B : RepresentationContext P p} : Payload B → Prop
  | .summary entry => entry.request.Licensed entry.intent
  | .evidence entry => entry.use.Licensed entry.intent

structure Protocol where
  UseID : Type r
  expected : UseID → Payload B
  active : UseID → Prop
  support : List UseID
  supports : ∀ id, active id → id ∈ support
  source_law : ∀ source, B.usedSources U a source ↔
    ∃ id, active id ∧ (expected id).source = source

variable {B U a}
variable (D : Protocol B U a)

/-- The submitted carrier is the exact codomain of the original descriptor
table, including its universes. -/
def UseData {X : Type u} {Y : Type v} (_ : X → Y) : Type v := Y

structure Raw where
  records : List D.UseID
  submitted : D.UseID → UseData D.expected

variable (R : Raw D)

def Covers : Prop := ∀ id, D.active id → id ∈ R.records

def Faithful : Prop := ∀ id, D.active id → id ∈ R.records → R.submitted id = D.expected id

def Checked : Prop := ∀ id, D.active id → id ∈ R.records → (R.submitted id).Licensed

def Declared : Prop := ∀ id, D.active id → B.declaredSources (D.expected id).source

def Validated : Prop := Covers D R ∧ Faithful D R ∧ Checked D R ∧ Declared D

inductive Fault where
  | missingUse
  | changedDescriptor
  | unlicensedUse
  | undeclaredSource
  deriving DecidableEq, Repr

def Failed (id : D.UseID) : Fault → Prop
  | .missingUse => D.active id ∧ id ∉ R.records
  | .changedDescriptor => D.active id ∧ id ∈ R.records ∧ R.submitted id ≠ D.expected id
  | .unlicensedUse => D.active id ∧ id ∈ R.records ∧ ¬ (R.submitted id).Licensed
  | .undeclaredSource => D.active id ∧ ¬ B.declaredSources (D.expected id).source

theorem failed_is_active (id : D.UseID) (fault : Fault) (failed : Failed D R id fault) : D.active id := by
  cases fault <;> exact failed.1

def allFaults : List Fault := [.missingUse, .changedDescriptor, .unlicensedUse, .undeclaredSource]

theorem mem_all_faults (fault : Fault) : fault ∈ allFaults := by cases fault <;> simp [allFaults]

/-- Enumerate original active-use support, rather than trusting raw records
as the support. Missing records are therefore retained as real violations. -/
def violations : List (D.UseID × Fault) := by
  classical
  exact D.support.flatMap fun id =>
    (allFaults.filter (fun fault => decide (Failed D R id fault))).map (fun fault => (id, fault))

theorem mem_violations (id : D.UseID) (fault : Fault) :
    (id, fault) ∈ violations D R ↔ Failed D R id fault := by
  classical
  constructor
  · intro member
    obtain ⟨other, _, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨tag, filtered, same⟩ := List.mem_map.mp mapped
    have equal : other = id ∧ tag = fault := Prod.mk.inj same
    obtain ⟨rfl, rfl⟩ := equal
    exact of_decide_eq_true (List.mem_filter.mp filtered).2
  · intro failed
    apply List.mem_flatMap.mpr
    refine ⟨id, D.supports id (failed_is_active D R id fault failed), ?_⟩
    apply List.mem_map.mpr
    exact ⟨fault, List.mem_filter.mpr ⟨mem_all_faults fault, decide_eq_true failed⟩, rfl⟩

theorem no_faults_iff_validated : (∀ id fault, ¬ Failed D R id fault) ↔ Validated D R := by
  classical
  constructor
  · intro none
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id active
      exact Classical.byContradiction (fun missing => none id .missingUse ⟨active, missing⟩)
    · intro id active recorded
      exact Classical.byContradiction (fun changed => none id .changedDescriptor ⟨active, recorded, changed⟩)
    · intro id active recorded
      exact Classical.byContradiction (fun failed => none id .unlicensedUse ⟨active, recorded, failed⟩)
    · intro id active
      exact Classical.byContradiction (fun missing => none id .undeclaredSource ⟨active, missing⟩)
  · rintro ⟨cover, faithful, checked, declared⟩ id fault failed
    cases fault with
    | missingUse => exact failed.2 (cover id failed.1)
    | changedDescriptor => exact failed.2.2 (faithful id failed.1 failed.2.1)
    | unlicensedUse => exact failed.2.2 (checked id failed.1 failed.2.1)
    | undeclaredSource => exact failed.2 (declared id failed.1)

theorem violations_empty_iff : violations D R = [] ↔ Validated D R := by
  rw [← no_faults_iff_validated D R]
  constructor
  · intro empty id fault failed
    have member := (mem_violations D R id fault).mpr failed
    rw [empty] at member
    exact List.not_mem_nil member
  · intro none
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨id, fault⟩ member
    exact none id fault ((mem_violations D R id fault).mp member)

theorem original_uses_licensed (validated : Validated D R) (id : D.UseID) (active : D.active id) :
    (D.expected id).Licensed := by
  have recorded := validated.1 id active
  have checked := validated.2.2.1 id active recorded
  rw [validated.2.1 id active recorded] at checked
  exact checked

theorem original_sources_declared (validated : Validated D R) :
    NoOverreading B.declaredSources (B.usedSources U a) := by
  intro source used
  obtain ⟨id, active, same⟩ := (D.source_law source).mp used
  rw [← same]
  exact validated.2.2.2 id active

theorem original_sources_covered (validated : Validated D R) (source : B.Source)
    (used : B.usedSources U a source) :
    ∃ id, D.active id ∧ id ∈ R.records ∧ (D.expected id).source = source := by
  obtain ⟨id, active, same⟩ := (D.source_law source).mp used
  exact ⟨id, active, validated.1 id active, same⟩

/-- False scope semantics at a fixed active original use cannot be repaired
by hiding its identity, relabelling its intent or changing its requested output. -/
theorem unlicensed_original_blocks (id : D.UseID) (active : D.active id)
    (failed : ¬ (D.expected id).Licensed) : ¬ Validated D R :=
  fun validated => failed (original_uses_licensed D R validated id active)

theorem summary_original_return (validated : Validated D R) (id : D.UseID) (active : D.active id)
    (entry : SummaryScope.Entry B) (same : D.expected id = .summary entry)
    (exactUse : entry.intent = .exact) : entry.request.Exact := by
  have licensed := original_uses_licensed D R validated id active
  rw [same] at licensed
  change entry.request.Licensed entry.intent at licensed
  rw [exactUse] at licensed
  exact licensed

theorem evidence_original_return (validated : Validated D R) (id : D.UseID) (active : D.active id)
    (entry : EvidenceEntry B) (same : D.expected id = .evidence entry)
    (theoremUse : entry.intent = .theoremUse) : entry.task.Uniform entry.use.target := by
  have licensed := original_uses_licensed D R validated id active
  rw [same] at licensed
  change entry.use.Licensed entry.intent at licensed
  rw [theoremUse] at licensed
  exact ScopeEvidence.validated_returns_original entry.task entry.use licensed

def withPolicy (I : DeclaredInstrumentJudgment.InstrumentFor B) :
    DeclaredInstrumentJudgment.InstrumentFor B :=
  SourcePolicyExtension.withRequirement B (Validated D R) I

theorem other_policies_retained (I : DeclaredInstrumentJudgment.InstrumentFor B) :
    (withPolicy D R I).vis = I.vis ∧ (withPolicy D R I).theta = I.theta ∧
    (withPolicy D R I).bridgePolicy = I.bridgePolicy ∧ (withPolicy D R I).auditPolicy = I.auditPolicy ∧
    (withPolicy D R I).nonclaimRegister = I.nonclaimRegister :=
  SourcePolicyExtension.other_policies_retained B (Validated D R) I

theorem useful_accepted_iff (I : DeclaredInstrumentJudgment.InstrumentFor B)
    (Γ : DeclaredInstrumentJudgment.Scope B) :
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B (withPolicy D R I)
      .useful PaperClaimStatus.accepted ↔
      Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧ Validated D R :=
  SourcePolicyExtension.useful_accepted_iff B U a (Validated D R) I Γ

theorem unlicensed_original_blocks_every_instrument (id : D.UseID) (active : D.active id)
    (failed : ¬ (D.expected id).Licensed) (I : DeclaredInstrumentJudgment.InstrumentFor B)
    (Γ : DeclaredInstrumentJudgment.Scope B) :
    ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B (withPolicy D R I)
      .useful PaperClaimStatus.accepted :=
  fun accepted => unlicensed_original_blocks D R id active failed ((useful_accepted_iff D R I Γ).mp accepted).2
end SixBirdsSAU.Framework.SourceUseIdentity
