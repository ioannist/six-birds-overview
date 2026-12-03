import SixBirdsSAU.Framework.CounterfeitPatterns
import Mathlib.Data.Set.Basic

/-!
An audit union retaining the identities of offending records at the original
profile. Visibility, mathematical eligibility, source declaration, permissions,
admissibility and the gate are tested separately. The source-scope slice here
tests used but undeclared sources; it does not implement every scope violation
listed in the source no-smuggling definition.
-/
namespace SixBirdsSAU.Framework.AuditResiduals

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

/-- These component laws bind the actual claim and source use to finite ledgers.
They do not store audit success, failure or a usefulness conclusion. -/
structure Ledger where
  instrument : Instrument
  claims : B.Claim ≃ instrument.Claim
  audit : VisibilityAudit instrument
  used : ∀ c, B.claimed U a c ↔ claims c ∈ audit.useRecords
  eligibility : B.Claim → Prop
  available : ∀ c, B.available c ↔ audit.Available (claims c) ∧ eligibility c
  sourceRecords : List B.Source
  source_complete : ∀ s, B.usedSources U a s → s ∈ sourceRecords

/-- Generalize a literalization ledger without choosing an additional hidden
record. Source completeness must still be established for the original use. -/
def fromLiteralization (L : CounterfeitPatterns.LiteralizationLedger B U a)
    (sources : List B.Source) (complete : ∀ s, B.usedSources U a s → s ∈ sources) :
    Ledger B U a where
  instrument := L.instrument
  claims := L.claims
  audit := L.audit
  used := L.used
  eligibility := L.eligibility
  available := L.available
  sourceRecords := sources
  source_complete := complete

inductive CoreIssue (Claim : Type u) where
  | inadmissible
  | ineligible (record : Claim)
  | notPermitted (record : Claim)

/-- Distinct constructors prevent a claim, a source and the F6 marker from
being confused even when their underlying carriers coincide. -/
inductive Record (Claim : Type u) (Source : Type v) where
  | overread (record : Claim)
  | undeclaredSource (source : Source)
  | core

variable (L : Ledger B U a)

def coreDefect : Set (CoreIssue B.Claim)
  | .inadmissible => ¬ B.admissible U
  | .ineligible c => B.claimed U a c ∧ ¬ L.eligibility c
  | .notPermitted c => B.claimed U a c ∧ ¬ B.permitted c

def corePasses : Prop :=
  B.admissible U ∧ NoOverreading L.eligibility (B.claimed U a) ∧
    NoOverreading B.permitted (B.claimed U a)

def overreadPart : Set (Record B.Claim B.Source) :=
  {r | ∃ c, r = .overread c ∧ L.audit.OverreadingDefect (L.claims c)}

def sourcePart : Set (Record B.Claim B.Source) :=
  {r | ∃ s, r = .undeclaredSource s ∧ B.usedSources U a s ∧ ¬ B.declaredSources s}

/-- As in the source F6 field, the residual is a single marker when the core
audit or actual gate fails. Individual core issues remain available above. -/
def corePart : Set (Record B.Claim B.Source) :=
  {r | r = .core ∧ ((∃ issue, issue ∈ coreDefect B U a L) ∨ B.gate U a ≠ .pass)}

def auditField : Set (Record B.Claim B.Source) :=
  overreadPart B U a L ∪ sourcePart B U a ∪ corePart B U a L

@[simp] theorem overread_mem (c : B.Claim) :
    Record.overread c ∈ auditField B U a L ↔
      L.audit.OverreadingDefect (L.claims c) := by
  simp [auditField, overreadPart, sourcePart, corePart]

@[simp] theorem source_mem (s : B.Source) :
    Record.undeclaredSource s ∈ auditField B U a L ↔
      B.usedSources U a s ∧ ¬ B.declaredSources s := by
  simp [auditField, overreadPart, sourcePart, corePart]

@[simp] theorem core_mem :
    Record.core ∈ auditField B U a L ↔
      (∃ issue, issue ∈ coreDefect B U a L) ∨ B.gate U a ≠ .pass := by
  simp [auditField, overreadPart, sourcePart, corePart]

theorem core_empty_iff : coreDefect B U a L = ∅ ↔ corePasses B U a L := by
  classical
  constructor
  · intro empty
    have none : ∀ issue, ¬ issue ∈ coreDefect B U a L := by simp [empty]
    refine ⟨Classical.byContradiction (none .inadmissible), ?_, ?_⟩
    · intro c used
      exact Classical.byContradiction (fun bad => none (.ineligible c) ⟨used, bad⟩)
    · intro c used
      exact Classical.byContradiction (fun bad => none (.notPermitted c) ⟨used, bad⟩)
  · rintro ⟨admissible, eligible, permitted⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro issue
    cases issue with
    | inadmissible => exact fun bad => bad admissible
    | ineligible c => exact fun bad => bad.2 (eligible c bad.1)
    | notPermitted c => exact fun bad => bad.2 (permitted c bad.1)

/-- Visibility availability and content eligibility are separate obligations.
In particular an ineligible visible record need not be an overread. -/
theorem availability_split : NoOverreading B.available (B.claimed U a) ↔
    L.audit.Passes ∧ NoOverreading L.eligibility (B.claimed U a) := by
  rw [visibility_audit_iff_no_overreading]
  constructor
  · intro allowed
    refine ⟨?_, ?_⟩
    · intro c used
      obtain ⟨record, rfl⟩ := L.claims.surjective c
      exact ((L.available record).mp (allowed record ((L.used record).mpr used))).1
    · intro c used
      exact ((L.available c).mp (allowed c used)).2
  · rintro ⟨visible, eligible⟩ c used
    exact (L.available c).mpr ⟨visible (L.claims c) ((L.used c).mp used), eligible c used⟩

theorem audit_empty_iff : auditField B U a L = ∅ ↔ B.AuditPasses U a := by
  classical
  constructor
  · intro empty
    have none : ∀ r, ¬ r ∈ auditField B U a L := by simp [empty]
    have coreEmpty : coreDefect B U a L = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro issue bad
      exact none .core ((core_mem B U a L).mpr (Or.inl ⟨issue, bad⟩))
    obtain ⟨admissible, eligible, permitted⟩ := (core_empty_iff B U a L).mp coreEmpty
    have gate : B.gate U a = .pass := Classical.byContradiction (fun bad =>
      none .core ((core_mem B U a L).mpr (Or.inr bad)))
    have visibility : L.audit.Passes := by
      intro c bad
      obtain ⟨record, rfl⟩ := L.claims.surjective c
      exact none (.overread record) ((overread_mem B U a L record).mpr bad)
    refine ⟨admissible, gate, (availability_split B U a L).mpr ⟨visibility, eligible⟩,
      ?_, permitted⟩
    intro s used
    exact Classical.byContradiction (fun bad =>
      none (.undeclaredSource s) ((source_mem B U a L s).mpr ⟨used, bad⟩))
  · rintro ⟨admissible, gate, available, sources, permitted⟩
    obtain ⟨visibility, eligible⟩ := (availability_split B U a L).mp available
    have coreEmpty := (core_empty_iff B U a L).mpr ⟨admissible, eligible, permitted⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r
    cases r with
    | overread c => exact fun bad => visibility _ ((overread_mem B U a L c).mp bad)
    | undeclaredSource s =>
      intro bad
      obtain ⟨used, missing⟩ := (source_mem B U a L s).mp bad
      exact missing (sources s used)
    | core =>
      intro bad
      rcases (core_mem B U a L).mp bad with ⟨issue, defect⟩ | rejected
      · simp [coreEmpty] at defect
      · exact rejected gate

/-- A finite support covers every residual record without erasing identity. -/
def support : List (Record B.Claim B.Source) :=
  (L.audit.useRecords.map fun c => .overread (L.claims.symm c)) ++
    (L.sourceRecords.map Record.undeclaredSource) ++ [.core]

theorem residual_in_support (r : Record B.Claim B.Source)
    (bad : r ∈ auditField B U a L) : r ∈ support B U a L := by
  cases r with
  | overread c =>
    have used := ((overread_mem B U a L c).mp bad).1
    have mapped : (Record.overread c : Record B.Claim B.Source) ∈ L.audit.useRecords.map
        (fun c => Record.overread (L.claims.symm c)) := by
      exact List.mem_map.mpr ⟨L.claims c, used, by simp⟩
    exact List.mem_append_left _ (List.mem_append_left _ mapped)
  | undeclaredSource s =>
    have used := ((source_mem B U a L s).mp bad).1
    have mapped : (Record.undeclaredSource s : Record B.Claim B.Source) ∈ L.sourceRecords.map Record.undeclaredSource :=
      List.mem_map.mpr ⟨s, L.source_complete s used, rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ mapped)
  | core => exact List.mem_append_right _ (List.mem_cons_self)

def starField (passes : Prop) : Set Unit := fun _ => ¬ passes

theorem star_empty_iff (passes : Prop) : starField passes = ∅ ↔ passes := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  change (∀ _ : Unit, ¬ ¬ passes) ↔ passes
  simp

/-- The first five source fields retain their empty/singleton convention. -/
def field (f : CertificateField) : Set Unit := starField (B.FieldPasses U a f)

def vectorEmpty : Prop :=
  (∀ f, f ≠ .audit → field B U a f = ∅) ∧ auditField B U a L = ∅

theorem vector_empty_iff : vectorEmpty B U a L ↔ RepresentationSAU B U a := by
  rw [representation_iff_all_fields]
  constructor
  · rintro ⟨first, audit⟩ f
    by_cases last : f = .audit
    · subst f
      exact (audit_empty_iff B U a L).mp audit
    · exact (star_empty_iff _).mp (first f last)
  · intro all
    exact ⟨fun f _ => (star_empty_iff _).mpr (all f),
      (audit_empty_iff B U a L).mpr (all .audit)⟩

end SixBirdsSAU.Framework.AuditResiduals
