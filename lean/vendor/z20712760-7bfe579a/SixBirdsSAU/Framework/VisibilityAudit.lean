import SixBirdsSAU.Framework.Core

/-!
The finite use-set and admissible visibility bridges from `def:sau-overread`.
Lists present finite sets; duplicate records do not affect defect membership.
Outside and unknown checks, when required, remain separate policy obligations.
-/

namespace SixBirdsSAU.Framework

structure VisibilityAudit (I : Instrument) where
  useRecords : List I.Claim
  visibilityBridges : List I.Bridge
  bridgesRecord : I.Bridge → I.Claim → Prop

variable {I : Instrument} (A : VisibilityAudit I)

namespace VisibilityAudit

def Bridged (record : I.Claim) : Prop :=
  ∃ bridge, bridge ∈ A.visibilityBridges ∧ I.bridgePolicy bridge ∧
    A.bridgesRecord bridge record

/-- The source defect as a set-membership predicate on the actual used records. -/
def OverreadingDefect (record : I.Claim) : Prop :=
  record ∈ A.useRecords ∧ I.vis record = .suppressed ∧ ¬ A.Bridged record

def Available (record : I.Claim) : Prop :=
  I.vis record ≠ .suppressed ∨ A.Bridged record

def Passes : Prop := ∀ record, ¬ A.OverreadingDefect record

end VisibilityAudit

theorem overreading_empty_iff_bridged : A.Passes ↔
    ∀ record, record ∈ A.useRecords → I.vis record = .suppressed → A.Bridged record := by
  constructor
  · intro emptyDefect record used suppressed
    apply Classical.byContradiction
    intro unbridged
    exact emptyDefect record ⟨used, suppressed, unbridged⟩
  · intro bridgeAll record defect
    exact defect.2.2 (bridgeAll record defect.1 defect.2.1)

theorem visibility_audit_iff_no_overreading : A.Passes ↔
    NoOverreading A.Available (fun record => record ∈ A.useRecords) := by
  rw [overreading_empty_iff_bridged]
  constructor
  · intro bridgeAll record used
    classical
    by_cases suppressed : I.vis record = .suppressed
    · exact Or.inr (bridgeAll record used suppressed)
    · exact Or.inl suppressed
  · intro noOverread record used suppressed
    rcases noOverread record used with visible | bridged
    · exact False.elim (visible suppressed)
    · exact bridged

theorem hidden_unbridged_is_overread (record : I.Claim) (used : record ∈ A.useRecords)
    (hidden : I.vis record = .suppressed) (unbridged : ¬ A.Bridged record) :
    A.OverreadingDefect record ∧ ¬ A.Passes := by
  have defect : A.OverreadingDefect record := ⟨used, hidden, unbridged⟩
  exact ⟨defect, fun passes => passes record defect⟩

theorem declared_admissible_bridge_removes_defect (record : I.Claim) (bridge : I.Bridge)
    (declared : bridge ∈ A.visibilityBridges) (admissible : I.bridgePolicy bridge)
    (bridges : A.bridgesRecord bridge record) : ¬ A.OverreadingDefect record := by
  intro defect
  exact defect.2.2 ⟨bridge, declared, admissible, bridges⟩

theorem nonsuppressed_has_no_overreading_defect (record : I.Claim)
    (visible : I.vis record ≠ .suppressed) : ¬ A.OverreadingDefect record := by
  intro defect
  exact visible defect.2.1

end SixBirdsSAU.Framework
