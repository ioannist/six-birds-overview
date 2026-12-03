import SixBirdsSAU.Framework.ExactSixUpgrade

/-!
Actual empty/singleton role residuals for a fixed raw candidate. Raw annotations
are retained even when malformed. Compilation copies their values into the
canonical FATCD records only after their primitive checks succeed. Header
legality and channel activation are separate from the role-evidence vector.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ExactSixResiduals
open NativePromotionBridge ExactSixUpgrade SixBirds
universe u
variable {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
  {E : SignatureSyntax.ErasedProfile} {B : Package F Γ₀ E} {C : Raw B}

structure RawSlot (I : Interpretation.{u} C) (role : Role) where
  witness : I.Witness role
  cluster : List RawRecord
  threshold : Annotation
  witnessRecord : Annotation
  level : Level
  levelRecord : Annotation
  visibilityRecord : Annotation

variable {I : Interpretation.{u} C} {role : Role}

structure RawSlot.Metadata (raw : RawSlot I role) (desc : Description) : Prop where
  nonemptyCluster : raw.cluster ≠ []
  fromDescription : ∀ r ∈ raw.cluster, r ∈ desc.raw
  kinds : AlignedProjection role raw.cluster
  thresholdMember : raw.threshold ∈ desc.annotations
  thresholdKind : raw.threshold.kind = .threshold
  thresholdTarget : ∃ r ∈ raw.cluster, raw.threshold.target = r.ident
  witnessMember : raw.witnessRecord ∈ desc.annotations
  witnessKind : raw.witnessRecord.kind = .witness
  levelMember : raw.levelRecord ∈ desc.annotations
  levelKind : raw.levelRecord.kind = .level
  levelTarget : ∃ r ∈ raw.cluster, raw.levelRecord.target = r.ident
  visibilityMember : raw.visibilityRecord ∈ desc.annotations
  visibilityKind : raw.visibilityRecord.kind = .visibility
  visibilityTarget : ∃ r ∈ raw.cluster, raw.visibilityRecord.target = r.ident
  collapse : HasAnnotationKind desc .collapse
  audit : HasAnnotationKind desc .audit
  losses : HasAnnotationKind desc .lift ∧ HasAnnotationKind desc .forget
  nonclaims : HasAnnotationKind desc .nonclaim

def RawSlot.ScopedChecks (raw : RawSlot I role) (D : Declaration B) : Prop :=
  I.aligned role raw.witness ∧ raw.level = I.level role raw.witness ∧
  D.instrument.Checks C.promoted D.scope (I.claim role raw.witness) ∧
  (∀ source ∈ I.sources role raw.witness, B.bridge.declaredSources source) ∧
  (∀ source ∈ I.sources role raw.witness, B.bridge.usedSources C.promoted C.answer source) ∧
  (D.instrument.vis (I.claim role raw.witness) = .visible ∨
    D.scope.Bridged D.instrument (I.claim role raw.witness))

def RawSlot.Checked (raw : RawSlot I role) (desc : Description) (D : Declaration B) : Prop :=
  raw.Metadata desc ∧ raw.ScopedChecks D

def RawSlot.toSlot (raw : RawSlot I role) (host : FATCD) (h : raw.Metadata host.desc) :
    Slot I host role where
  witness := raw.witness
  projection := {
    attachment := {
      cluster := raw.cluster
      cluster_nonempty := h.nonemptyCluster
      cluster_from_description := h.fromDescription
      threshold := raw.threshold
      threshold_in_description := h.thresholdMember
      thresholdIsDeclared := h.thresholdKind
      thresholdTargetsCluster := h.thresholdTarget
      witness := raw.witnessRecord
      witness_in_description := h.witnessMember
      witnessIsDeclared := h.witnessKind
      level := raw.level
      collapseRecorded := h.collapse
      auditRecorded := h.audit }
    aligned := h.kinds
    collapseCasesRecorded := h.collapse
    lossesAndLiftsRecorded := h.losses
    nonclaimsPreserved := h.nonclaims }
  levelRecord := raw.levelRecord
  levelMember := h.levelMember
  levelKind := h.levelKind
  levelTarget := h.levelTarget
  visibilityRecord := raw.visibilityRecord
  visibilityMember := h.visibilityMember
  visibilityKind := h.visibilityKind
  visibilityTarget := h.visibilityTarget

def RawSlot.compile (raw : RawSlot I role) (host : FATCD) : Option (Slot I host role) := by
  classical
  exact if h : raw.Metadata host.desc then some (raw.toSlot host h) else none

theorem scoped_checks_exact (raw : RawSlot I role) (host : FATCD)
    (h : raw.Metadata host.desc) (D : Declaration B) :
    Slot.Checks I (raw.toSlot host h) D ↔ raw.ScopedChecks D := Iff.rfl

def RawSlot.ofSlot {host : FATCD} (slot : Slot I host role) : RawSlot I role where
  witness := slot.witness
  cluster := slot.projection.attachment.cluster
  threshold := slot.projection.attachment.threshold
  witnessRecord := slot.projection.attachment.witness
  level := slot.projection.attachment.level
  levelRecord := slot.levelRecord
  visibilityRecord := slot.visibilityRecord

theorem of_slot_metadata {host : FATCD} (slot : Slot I host role) :
    (RawSlot.ofSlot slot).Metadata host.desc :=
  ⟨slot.projection.attachment.cluster_nonempty, slot.projection.attachment.cluster_from_description,
    slot.projection.aligned, slot.projection.attachment.threshold_in_description,
    slot.projection.attachment.thresholdIsDeclared, slot.projection.attachment.thresholdTargetsCluster,
    slot.projection.attachment.witness_in_description, slot.projection.attachment.witnessIsDeclared,
    slot.levelMember, slot.levelKind, slot.levelTarget, slot.visibilityMember, slot.visibilityKind,
    slot.visibilityTarget, slot.projection.collapseCasesRecorded, slot.projection.attachment.auditRecorded,
    slot.projection.lossesAndLiftsRecorded, slot.projection.nonclaimsPreserved⟩

theorem of_slot_scoped_checks {host : FATCD} (slot : Slot I host role) (D : Declaration B) :
    (RawSlot.ofSlot slot).ScopedChecks D ↔ Slot.Checks I slot D := Iff.rfl

/-- Compilation keeps every original raw field, including the actual witness;
it only supplies proofs of their required properties. -/
theorem raw_roundtrip (raw : RawSlot I role) (host : FATCD) (h : raw.Metadata host.desc) :
    RawSlot.ofSlot (raw.toSlot host h) = raw := by
  cases raw
  rfl

structure Candidate (I : Interpretation.{u} C) where
  description : Description
  status : Role → ChannelStatus
  slots : ∀ role, Option (RawSlot I role)

variable (R : Candidate I)

def Candidate.HeaderChecked : Prop :=
  FiniteDescription R.description ∧ ClosedDescription R.description ∧
  AuditedDescription R.description ∧
  ∀ role, R.status role = .activeProjection → RoleKindPresent R.description role

def Candidate.hostOf (h : R.HeaderChecked) : FATCD :=
  ⟨R.description, h.1, h.2.1, h.2.2.1⟩

def Candidate.ledgerOf (h : R.HeaderChecked) : Ledger I where
  host := R.hostOf h
  decomposition := {
    status := R.status
    classify := classifyResidual
    classifyCovered := classifyResidual_covered
    activeSound := h.2.2.2
    exactChannels := primitiveRoles_length
    auditCarried := h.2.2.1
    nonclaimsCarried := true }
  slots := fun role => (R.slots role).bind (fun raw => raw.compile (R.hostOf h))

theorem compiled_well_formed (h : R.HeaderChecked) :
    WellFormedDecomposition (R.ledgerOf h).decomposition :=
  ⟨rfl, rfl, rfl, classifyResidual_covered, h.2.2.2⟩

theorem compiled_description_exact (h : R.HeaderChecked) :
    (R.ledgerOf h).host.desc = R.description := rfl

theorem compiled_status_exact (h : R.HeaderChecked) :
    (R.ledgerOf h).decomposition.status = R.status := rfl

theorem compiled_slot_raw_exact (h : R.HeaderChecked) (role : Role) (raw : RawSlot I role)
    (selected : Slot I (R.hostOf h) role) (original : R.slots role = some raw)
    (compiled : (R.ledgerOf h).slots role = some selected) : RawSlot.ofSlot selected = raw := by
  classical
  change (R.slots role).bind (fun raw => raw.compile (R.hostOf h)) = some selected at compiled
  rw [original] at compiled
  simp only [Option.bind_some, RawSlot.compile] at compiled
  split at compiled
  · have same := Option.some.inj compiled
    rw [← same]
    exact raw_roundtrip _ _ _
  · cases compiled

def Candidate.compile : Option (Ledger I) := by
  classical
  exact if h : R.HeaderChecked then some (R.ledgerOf h) else none

def Candidate.EvidenceChecks (D : Declaration B) (role : Role) : Prop :=
  ∃ raw, R.slots role = some raw ∧ raw.Checked R.description D

/-- This is exactly the source role-evidence condition, on the unchanged raw
records. Activation labels and ordinary/native validation have separate tests. -/
def component (D : Declaration B) (role : Role) : Set Unit := by
  classical
  exact if R.EvidenceChecks D role then ∅ else {()}

def vector (D : Declaration B) : Role → Set Unit := component R D

def failures (D : Declaration B) : Set Role :=
  {role | () ∈ vector R D role}

def vectorEmpty (D : Declaration B) : Prop :=
  ∀ role, vector R D role = ∅

theorem component_empty_iff (D : Declaration B) (role : Role) :
    component R D role = ∅ ↔ R.EvidenceChecks D role := by
  classical
  by_cases checked : R.EvidenceChecks D role <;> simp [component, checked]

theorem component_star_iff (D : Declaration B) (role : Role) :
    () ∈ component R D role ↔ ¬ R.EvidenceChecks D role := by
  classical
  by_cases checked : R.EvidenceChecks D role <;> simp [component, checked]

theorem component_singleton_iff (D : Declaration B) (role : Role) :
    component R D role = {()} ↔ ¬ R.EvidenceChecks D role := by
  classical
  by_cases checked : R.EvidenceChecks D role <;> simp [component, checked]

theorem component_shape (D : Declaration B) (role : Role) :
    component R D role = ∅ ∨ component R D role = {()} := by
  classical
  by_cases checked : R.EvidenceChecks D role <;> simp [component, checked]

theorem vector_empty_iff (D : Declaration B) :
    vectorEmpty R D ↔ ∀ role, R.EvidenceChecks D role := by
  simp only [vectorEmpty, vector, component_empty_iff]

theorem failure_mem_iff (D : Declaration B) (role : Role) :
    role ∈ failures R D ↔ ¬ R.EvidenceChecks D role := component_star_iff R D role

theorem failures_empty_iff (D : Declaration B) : failures R D = ∅ ↔ vectorEmpty R D := by
  classical
  simp only [Set.eq_empty_iff_forall_notMem, failure_mem_iff, not_not, vector_empty_iff]

theorem failure_nonempty_iff (D : Declaration B) :
    (failures R D).Nonempty ↔ ¬ vectorEmpty R D := by
  rw [Set.nonempty_iff_ne_empty]
  exact not_congr (failures_empty_iff R D)

theorem compiled_checks_iff (h : R.HeaderChecked) (D : Declaration B) (role : Role) :
    (R.ledgerOf h).Checks D role ↔ R.EvidenceChecks D role ∧ R.status role = .activeProjection := by
  classical
  cases original : R.slots role with
  | none => simp [Ledger.Checks, Candidate.ledgerOf, Candidate.EvidenceChecks, original]
  | some raw =>
    by_cases metadata : raw.Metadata R.description
    · simp [Ledger.Checks, Candidate.ledgerOf, Candidate.EvidenceChecks, original,
        RawSlot.compile, RawSlot.Checked, Candidate.hostOf, metadata,
        scoped_checks_exact, and_comm]
    · simp [Ledger.Checks, Candidate.ledgerOf, Candidate.EvidenceChecks, original,
        RawSlot.compile, RawSlot.Checked, Candidate.hostOf, metadata]

/-- Certification is for this exact candidate and its value-preserving compile;
it never quantifies over an arbitrary repaired or alternative role ledger. -/
def Candidate.Certified (D : Declaration B) : Prop :=
  ∃ ledger, R.compile = some ledger ∧ Nonempty (Certificate ledger D)

theorem certified_iff (D : Declaration B) :
    R.Certified D ↔ R.HeaderChecked ∧ RepresentationSAU B.bridge C.promoted C.answer ∧
      (∀ role, R.status role = .activeProjection) ∧ vectorEmpty R D := by
  classical
  by_cases header : R.HeaderChecked
  · simp only [Candidate.Certified, Candidate.compile, dif_pos header, Option.some.injEq,
      exists_eq_left', certificate_iff, compiled_well_formed R header, true_and,
      compiled_checks_iff, vector_empty_iff]
    constructor
    · rintro ⟨ordinary, checked⟩
      exact ⟨header, ordinary, fun role => (checked role).2, fun role => (checked role).1⟩
    · rintro ⟨_, ordinary, active, checked⟩
      exact ⟨ordinary, fun role => ⟨checked role, active role⟩⟩
  · simp [Candidate.Certified, Candidate.compile, header]

/-- Source proposition prop:sau-exact-six-failure. A nonempty role residual
blocks this candidate's exact-six certificate. It does not negate ordinary SAU
or deny that an independently repaired candidate can succeed. -/
theorem exact_six_failure (D : Declaration B) (nonempty : (failures R D).Nonempty) :
    ¬ R.Certified D := by
  intro certified
  obtain ⟨role, bad⟩ := nonempty
  have checked := (vector_empty_iff R D).mp ((certified_iff R D).mp certified).2.2.2 role
  exact (failure_mem_iff R D role).mp bad checked

theorem validated_failure (D : Declaration B) (validated : C.Validated D)
    (nonempty : (failures R D).Nonempty) :
    RepresentationSAU B.bridge C.promoted C.answer ∧ ¬ R.Certified D :=
  ⟨submitted_validated_implies_certificate _ _ _ C.submission validated.1,
    exact_six_failure R D nonempty⟩

end SixBirdsSAU.Framework.ExactSixResiduals
end
