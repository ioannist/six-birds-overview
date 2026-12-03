import AuditSurvival.Realizer.Role

/-! # Role-indexed realizer entries -/

namespace AuditSurvival

structure RealizerEntry where
  role : RealizerRole
  subject : String
  actor : ActorId
  witness : WitnessId
  scope : ScopeId
  stage : String
  disposition : String
  sourceRefs : List SourceId
  auditRefs : List String
  deriving Repr, DecidableEq

namespace RealizerEntry

def WellFormed (entry : RealizerEntry) : Prop :=
  entry.subject ≠ "" ∧ entry.actor ≠ "" ∧ entry.witness ≠ "" ∧
  entry.scope ≠ "" ∧ entry.stage ≠ "" ∧ entry.disposition ≠ ""

instance (entry : RealizerEntry) : Decidable entry.WellFormed := by
  unfold WellFormed
  infer_instance


def entriesForRole (role : RealizerRole)
    (entries : List RealizerEntry) : List RealizerEntry :=
  entries.filter fun entry => decide (entry.role = role)


def actorsForRole (role : RealizerRole)
    (entries : List RealizerEntry) : List ActorId :=
  (entriesForRole role entries).map fun entry => entry.actor


def hasRole (role : RealizerRole) (entries : List RealizerEntry) : Prop :=
  ∃ entry, entry ∈ entries ∧ entry.role = role

instance (role : RealizerRole) (entries : List RealizerEntry) :
    Decidable (hasRole role entries) := by
  unfold hasRole
  infer_instance


def replaceRoleActor (role : RealizerRole) (actor : ActorId)
    (entries : List RealizerEntry) : List RealizerEntry :=
  entries.map fun entry =>
    if entry.role = role then { entry with actor := actor } else entry


def replaceRoleDisposition (role : RealizerRole) (disposition : String)
    (entries : List RealizerEntry) : List RealizerEntry :=
  entries.map fun entry =>
    if entry.role = role then { entry with disposition := disposition }
      else entry


/-- Replace every entry of one role by a proof-carrying new entry.  Finite
receipt policies normally require a unique entry per required role, but the
operation is defined for the general role-indexed list. -/
def replaceRoleEntry (role : RealizerRole) (replacement : RealizerEntry)
    (entries : List RealizerEntry) : List RealizerEntry :=
  entries.map fun entry => if entry.role = role then replacement else entry

end RealizerEntry
end AuditSurvival

namespace AuditSurvival
namespace RealizerEntry

/-- Replacing the actor of one role preserves well-formedness when the new actor
is named. -/
theorem replaceRoleActor_all_wellFormed
    (role : RealizerRole) (actor : ActorId) (hActor : actor ≠ "")
    {entries : List RealizerEntry}
    (hEntries : ∀ entry ∈ entries, RealizerEntry.WellFormed entry) :
    ∀ entry ∈ replaceRoleActor role actor entries,
      RealizerEntry.WellFormed entry := by
  induction entries with
  | nil => simp [replaceRoleActor]
  | cons head tail ih =>
      have hHead := hEntries head (by simp)
      have hTail : ∀ entry ∈ tail, RealizerEntry.WellFormed entry := by
        intro entry hMem
        exact hEntries entry (by simp [hMem])
      intro entry hMem
      simp only [replaceRoleActor, List.map_cons, List.mem_cons] at hMem
      rcases hMem with rfl | hMem
      · by_cases hRole : head.role = role
        · simp only [hRole, ↓reduceIte]
          unfold RealizerEntry.WellFormed at hHead ⊢
          exact ⟨hHead.1, hActor, hHead.2.2.1, hHead.2.2.2.1,
            hHead.2.2.2.2.1, hHead.2.2.2.2.2⟩
        · simpa [hRole] using hHead
      · exact ih hTail entry hMem

/-- Replacing the actor of one role leaves every distinct role projection
unchanged. -/
theorem entriesForRole_replaceRoleActor_of_ne
    {role changed : RealizerRole} (hNe : role ≠ changed)
    (actor : ActorId) (entries : List RealizerEntry) :
    entriesForRole role (replaceRoleActor changed actor entries) =
      entriesForRole role entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      by_cases hHeadChanged : head.role = changed
      · have hHeadRole : head.role ≠ role := by
          intro h
          exact hNe (h.symm.trans hHeadChanged)
        have hChangedRole : changed ≠ role := by
          intro h
          exact hNe h.symm
        calc
          entriesForRole role (replaceRoleActor changed actor (head :: tail)) =
              entriesForRole role (replaceRoleActor changed actor tail) := by
                simp [replaceRoleActor, entriesForRole, hHeadChanged,
                  hChangedRole]
          _ = entriesForRole role tail := ih
          _ = entriesForRole role (head :: tail) := by
                simp [entriesForRole, hHeadRole]
      · by_cases hHeadRole : head.role = role
        · calc
            entriesForRole role (replaceRoleActor changed actor (head :: tail)) =
                head :: entriesForRole role (replaceRoleActor changed actor tail) := by
                  simp [replaceRoleActor, entriesForRole, hHeadRole, hNe]
            _ = head :: entriesForRole role tail := by rw [ih]
            _ = entriesForRole role (head :: tail) := by
                  simp [entriesForRole, hHeadRole]
        · calc
            entriesForRole role (replaceRoleActor changed actor (head :: tail)) =
                entriesForRole role (replaceRoleActor changed actor tail) := by
                  simp [replaceRoleActor, entriesForRole, hHeadChanged, hHeadRole]
            _ = entriesForRole role tail := ih
            _ = entriesForRole role (head :: tail) := by
                  simp [entriesForRole, hHeadRole]

/-- The corresponding actor projection is unchanged for a distinct role. -/
theorem actorsForRole_replaceRoleActor_of_ne
    {role changed : RealizerRole} (hNe : role ≠ changed)
    (actor : ActorId) (entries : List RealizerEntry) :
    actorsForRole role (replaceRoleActor changed actor entries) =
      actorsForRole role entries := by
  simp [actorsForRole, entriesForRole_replaceRoleActor_of_ne hNe]

end RealizerEntry
end AuditSurvival

namespace AuditSurvival
namespace RealizerEntry

/-- Replacing one declared role by an entry of the same role leaves every
distinct role projection unchanged. -/
theorem entriesForRole_replaceRoleEntry_of_ne
    {role changed : RealizerRole} (hNe : role ≠ changed)
    (replacement : RealizerEntry) (hReplacement : replacement.role = changed)
    (entries : List RealizerEntry) :
    entriesForRole role (replaceRoleEntry changed replacement entries) =
      entriesForRole role entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      by_cases hChanged : head.role = changed
      · have hHeadNotRole : head.role ≠ role := by
          intro hRole
          exact hNe (hRole.symm.trans hChanged)
        have hReplacementNotRole : replacement.role ≠ role := by
          intro hRole
          exact hNe (hRole.symm.trans hReplacement)
        calc
          entriesForRole role (replaceRoleEntry changed replacement (head :: tail)) =
              entriesForRole role (replaceRoleEntry changed replacement tail) := by
                simp [replaceRoleEntry, entriesForRole, hChanged,
                  hReplacementNotRole]
          _ = entriesForRole role tail := ih
          _ = entriesForRole role (head :: tail) := by
                simp [entriesForRole, hHeadNotRole]
      · by_cases hHeadRole : head.role = role
        · calc
            entriesForRole role (replaceRoleEntry changed replacement (head :: tail)) =
                head :: entriesForRole role
                  (replaceRoleEntry changed replacement tail) := by
                    simp [replaceRoleEntry, entriesForRole, hHeadRole, hNe]
            _ = head :: entriesForRole role tail := by rw [ih]
            _ = entriesForRole role (head :: tail) := by
                  simp [entriesForRole, hHeadRole]
        · calc
            entriesForRole role (replaceRoleEntry changed replacement (head :: tail)) =
                entriesForRole role (replaceRoleEntry changed replacement tail) := by
                  simp [replaceRoleEntry, entriesForRole, hChanged, hHeadRole]
            _ = entriesForRole role tail := ih
            _ = entriesForRole role (head :: tail) := by
                  simp [entriesForRole, hHeadRole]

/-- The corresponding actor projection is unchanged for every distinct role. -/
theorem actorsForRole_replaceRoleEntry_of_ne
    {role changed : RealizerRole} (hNe : role ≠ changed)
    (replacement : RealizerEntry) (hReplacement : replacement.role = changed)
    (entries : List RealizerEntry) :
    actorsForRole role (replaceRoleEntry changed replacement entries) =
      actorsForRole role entries := by
  simp [actorsForRole,
    entriesForRole_replaceRoleEntry_of_ne hNe replacement hReplacement entries]

end RealizerEntry
end AuditSurvival
