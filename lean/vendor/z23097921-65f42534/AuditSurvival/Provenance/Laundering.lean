import AuditSurvival.Provenance.Compilation

/-!
# Dependency sweeps and provenance laundering
-/

namespace AuditSurvival
namespace Provenance

/-- Ten genealogy coordinates protected by the Phase-4 laundering audit. -/
inductive ProtectedField where
  | sourceIdentity
  | sourceVersion
  | sourceRoot
  | price
  | bridge
  | audit
  | attribution
  | residual
  | nonclaim
  | history
  deriving Repr, DecidableEq

structure LaunderingProfile where
  sourceIdentityDeleted : Bool
  sourceVersionBlanked : Bool
  sourceRootChanged : Bool
  priceZeroed : Bool
  bridgeDeleted : Bool
  auditDeleted : Bool
  attributionErased : Bool
  residualDeleted : Bool
  nonclaimDeleted : Bool
  historyDeleted : Bool
  deriving Repr, DecidableEq

namespace LaunderingProfile

def pristine : LaunderingProfile :=
  { sourceIdentityDeleted := false,
    sourceVersionBlanked := false,
    sourceRootChanged := false,
    priceZeroed := false,
    bridgeDeleted := false,
    auditDeleted := false,
    attributionErased := false,
    residualDeleted := false,
    nonclaimDeleted := false,
    historyDeleted := false }

def PreservesProtectedGenealogy (profile : LaunderingProfile) : Prop :=
  profile = pristine

def AnyDefect (profile : LaunderingProfile) : Prop :=
  profile.sourceIdentityDeleted = true ∨
  profile.sourceVersionBlanked = true ∨
  profile.sourceRootChanged = true ∨
  profile.priceZeroed = true ∨
  profile.bridgeDeleted = true ∨
  profile.auditDeleted = true ∨
  profile.attributionErased = true ∨
  profile.residualDeleted = true ∨
  profile.nonclaimDeleted = true ∨
  profile.historyDeleted = true

theorem any_defect_invalidates {profile : LaunderingProfile}
    (hDefect : AnyDefect profile) :
    ¬ profile.PreservesProtectedGenealogy := by
  intro hPreserves
  rw [hPreserves] at hDefect
  simp [AnyDefect, pristine] at hDefect

end LaunderingProfile

/-- Explicit downstream action and status event required for a removed
residual.  A prose reason without an append-only event is not a discharge. -/
structure ResidualSweep where
  sweepId : String
  residualId : String
  action : String
  reason : String
  event : ProvenanceEvent
  deriving Repr, DecidableEq

def ResidualDeleted (old newer : List ResidualRef)
    (residual : ResidualRef) : Prop :=
  residual ∈ old ∧ residual ∉ newer

/-- A sweep covers a residual only when it is named, reasoned, and represented
by an explicit discharged event. -/
def SweepCovers (sweep : ResidualSweep) (residual : ResidualRef) : Prop :=
  sweep.sweepId ≠ "" ∧
  sweep.residualId = residual.residualId ∧
  sweep.action ≠ "" ∧ sweep.reason ≠ "" ∧
  sweep.event.eventId ≠ "" ∧
  sweep.event.subject = residual.subject ∧
  sweep.event.disposition = .discharged

structure ResidualScopeChange where
  oldResiduals : List ResidualRef
  newResiduals : List ResidualRef
  oldHistory : History
  newHistory : History
  sweeps : List ResidualSweep
  deriving Repr, DecidableEq

namespace ResidualScopeChange

/-- Every removed residual has an authorized, explicit disposition event, and
history itself remains append-only. -/
def SweepRequired (change : ResidualScopeChange) : Prop :=
  ∀ residual, ResidualDeleted change.oldResiduals change.newResiduals residual →
    ∃ sweep, sweep ∈ change.sweeps ∧ SweepCovers sweep residual ∧
      sweep.event ∈ change.newHistory

def PreservesOrSweeps (change : ResidualScopeChange) : Prop :=
  AppendOnly change.oldHistory change.newHistory ∧
  ∀ residual, residual ∈ change.oldResiduals →
    residual ∈ change.newResiduals ∨
      ∃ sweep, sweep ∈ change.sweeps ∧ SweepCovers sweep residual ∧
        sweep.event ∈ change.newHistory

def SilentDeletion (change : ResidualScopeChange) : Prop :=
  ∃ residual,
    residual ∈ change.oldResiduals ∧
    residual ∉ change.newResiduals ∧
    ∀ sweep, sweep ∈ change.sweeps →
      ¬ (SweepCovers sweep residual ∧ sweep.event ∈ change.newHistory)

/-- Exact named invalidity predicate required by the frozen Phase-4 contract. -/
def ProvenanceInvalid (change : ResidualScopeChange) : Prop :=
  change.SilentDeletion

end ResidualScopeChange

/-- Valid scope change excludes silent residual deletion. -/
theorem silent_deletion_invalid (change : ResidualScopeChange) :
    change.SilentDeletion → ¬ change.PreservesOrSweeps := by
  intro hSilent hValid
  rcases hValid with ⟨_hHistory, hCoverage⟩
  rcases hSilent with ⟨residual, hOld, hNew, hNoSweep⟩
  rcases hCoverage residual hOld with hStill | hSweep
  · exact hNew hStill
  · rcases hSweep with ⟨sweep, hMem, hCovers, hEvent⟩
    exact hNoSweep sweep hMem ⟨hCovers, hEvent⟩

/-- Whenever a valid change removes a residual, its discharge event is
explicitly present in the append-only target history. -/
theorem removed_residual_has_explicit_disposition_event
    (change : ResidualScopeChange)
    (hValid : change.PreservesOrSweeps)
    (residual : ResidualRef)
    (hDeleted : ResidualDeleted change.oldResiduals change.newResiduals residual) :
    ∃ sweep, sweep ∈ change.sweeps ∧ SweepCovers sweep residual ∧
      sweep.event ∈ change.newHistory := by
  rcases hValid with ⟨_hHistory, hCoverage⟩
  rcases hDeleted with ⟨hOld, hNew⟩
  rcases hCoverage residual hOld with hStill | hSweep
  · exact False.elim (hNew hStill)
  · exact hSweep

/-- Residual transition may dissolve one old obstruction and create a new
cross-term obstruction at the same join. -/
structure JoinResidualChange where
  oldResiduals : List ResidualRef
  dissolved : List ResidualRef
  created : List ResidualRef
  newResiduals : List ResidualRef
  deriving Repr, DecidableEq

def SimultaneousDissolutionAndCreation (change : JoinResidualChange) : Prop :=
  change.dissolved ≠ [] ∧ change.created ≠ [] ∧
  (∀ residual, residual ∈ change.dissolved →
    residual ∈ change.oldResiduals ∧ residual ∉ change.newResiduals) ∧
  (∀ residual, residual ∈ change.created →
    residual ∉ change.oldResiduals ∧ residual ∈ change.newResiduals)

end Provenance
end AuditSurvival
