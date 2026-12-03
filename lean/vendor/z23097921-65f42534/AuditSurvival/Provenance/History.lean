import AuditSurvival.Provenance.Basic

/-!
# Append-only provenance history
-/

namespace AuditSurvival
namespace Provenance

/-- Literal prefix extension on any ledger. -/
def AppendOnly {Entry : Type} (old newer : List Entry) : Prop :=
  ∃ suffix, newer = old ++ suffix

/-- Every old entry remains present. -/
def OccurrencePreserving {Entry : Type} (old newer : List Entry) : Prop :=
  ∀ entry, entry ∈ old → entry ∈ newer

namespace AppendOnly

theorem refl {Entry : Type} (history : List Entry) :
    AppendOnly history history := by
  exact ⟨[], by simp⟩

theorem trans {Entry : Type} {first middle last : List Entry}
    (hFirstMiddle : AppendOnly first middle)
    (hMiddleLast : AppendOnly middle last) :
    AppendOnly first last := by
  rcases hFirstMiddle with ⟨suffixOne, hOne⟩
  rcases hMiddleLast with ⟨suffixTwo, hTwo⟩
  refine ⟨suffixOne ++ suffixTwo, ?_⟩
  calc
    last = middle ++ suffixTwo := hTwo
    _ = (first ++ suffixOne) ++ suffixTwo := by rw [hOne]
    _ = first ++ (suffixOne ++ suffixTwo) := by simp [List.append_assoc]

theorem append {Entry : Type} (history : List Entry) (entry : Entry) :
    AppendOnly history (history ++ [entry]) := by
  exact ⟨[entry], rfl⟩

theorem occurrencePreserving {Entry : Type} {old newer : List Entry}
    (h : AppendOnly old newer) : OccurrencePreserving old newer := by
  intro entry hEntry
  rcases h with ⟨suffix, rfl⟩
  exact List.mem_append_left suffix hEntry

end AppendOnly

abbrev History := List ProvenanceEvent
abbrev HistoryExtends := @AppendOnly ProvenanceEvent

def Occurs (event : ProvenanceEvent) (history : History) : Prop :=
  event ∈ history

def appendEvent (history : History) (event : ProvenanceEvent) : History :=
  history ++ [event]

theorem appendEvent_extends (history : History) (event : ProvenanceEvent) :
    AppendOnly history (appendEvent history event) :=
  AppendOnly.append history event

theorem appendEvent_preserves_old
    (history : History) (newEvent oldEvent : ProvenanceEvent)
    (hOld : Occurs oldEvent history) :
    Occurs oldEvent (appendEvent history newEvent) :=
  AppendOnly.occurrencePreserving (appendEvent_extends history newEvent)
    oldEvent hOld

theorem appendEvent_contains_new (history : History) (event : ProvenanceEvent) :
    Occurs event (appendEvent history event) := by
  simp [Occurs, appendEvent]

def ProvenanceEvent.withDisposition (event : ProvenanceEvent)
    (newDisposition : Disposition) (newStage : Nat) : ProvenanceEvent :=
  { event with disposition := newDisposition, stage := newStage }

def appendStatusUpdate (history : History) (event : ProvenanceEvent)
    (newDisposition : Disposition) (newStage : Nat) : History :=
  appendEvent history (event.withDisposition newDisposition newStage)

theorem statusUpdate_extends
    (history : History) (event : ProvenanceEvent)
    (newDisposition : Disposition) (newStage : Nat) :
    AppendOnly history
      (appendStatusUpdate history event newDisposition newStage) :=
  AppendOnly.append history (event.withDisposition newDisposition newStage)

theorem statusUpdate_preserves_old
    (history : History) (event : ProvenanceEvent)
    (newDisposition : Disposition) (newStage : Nat)
    (hOld : Occurs event history) :
    Occurs event (appendStatusUpdate history event newDisposition newStage) :=
  AppendOnly.occurrencePreserving
    (statusUpdate_extends history event newDisposition newStage) event hOld

theorem statusUpdate_contains_new
    (history : History) (event : ProvenanceEvent)
    (newDisposition : Disposition) (newStage : Nat) :
    Occurs (event.withDisposition newDisposition newStage)
      (appendStatusUpdate history event newDisposition newStage) :=
  appendEvent_contains_new history (event.withDisposition newDisposition newStage)

/-- Old events survive a chain of compatible append-only transformations. -/
theorem occurrence_survives_composed_extensions
    {first middle last : History}
    (hFirstMiddle : AppendOnly first middle)
    (hMiddleLast : AppendOnly middle last)
    {event : ProvenanceEvent}
    (hOccurs : Occurs event first) :
    Occurs event last :=
  AppendOnly.occurrencePreserving
    (AppendOnly.trans hFirstMiddle hMiddleLast) event hOccurs

end Provenance
end AuditSurvival
