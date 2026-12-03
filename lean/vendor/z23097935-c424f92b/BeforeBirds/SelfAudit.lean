import BeforeBirds.HistoricalReceipt

/-!
# Finite receipt-audit towers and receipt non-finality

A complete inventory certificate is admitted only when its auditor lies at a
strictly higher level than the inventory being certified.  The theorem is
finite and structural: it does not assert an infinite regress, and it does not
rule out stronger reflective systems with additional principles.
-/
namespace BeforeBirds

/-- A finite audit tower has levels `0, ..., topLevel`.  Its certificate
relation is bounded by the tower, strictly ascending, and covers every level
strictly below the top. -/
structure FiniteAuditTower where
  topLevel : Nat
  certifiesCompleteInventory : Nat → Nat → Prop
  certificateInBounds :
    ∀ {subjectLevel auditorLevel},
      certifiesCompleteInventory subjectLevel auditorLevel →
        subjectLevel ≤ topLevel ∧ auditorLevel ≤ topLevel
  strictAscent :
    ∀ {subjectLevel auditorLevel},
      certifiesCompleteInventory subjectLevel auditorLevel →
        subjectLevel < auditorLevel
  lowerCoverage :
    ∀ subjectLevel, subjectLevel < topLevel →
      ∃ auditorLevel, certifiesCompleteInventory subjectLevel auditorLevel

/-- A receipt inventory located at one audit level.  The entry type is generic:
the non-finality theorem depends on level structure, not on receipt payload. -/
structure ReceiptInventory (Receipt : Type u) where
  level : Nat
  entries : List Receipt

/-- A proof-bearing certificate that one in-tower instrument completely audits
the declared inventory. -/
structure CompleteInventoryCertificate
    (tower : FiniteAuditTower) (inventory : ReceiptInventory Receipt) where
  auditorLevel : Nat
  certificate :
    tower.certifiesCompleteInventory inventory.level auditorLevel

namespace FiniteAuditTower

/-- The canonical top-level inventory with an arbitrary finite receipt list. -/
def topInventory (tower : FiniteAuditTower) (entries : List Receipt) :
    ReceiptInventory Receipt where
  level := tower.topLevel
  entries := entries

/-- Every covered lower inventory has a proof-bearing certificate from a
strictly higher in-tower level. -/
theorem lower_inventory_has_higher_certificate
    (tower : FiniteAuditTower) (inventory : ReceiptInventory Receipt)
    (hLower : inventory.level < tower.topLevel) :
    ∃ certificate : CompleteInventoryCertificate tower inventory,
      inventory.level < certificate.auditorLevel := by
  rcases tower.lowerCoverage inventory.level hLower with
    ⟨auditorLevel, hCertificate⟩
  exact
    ⟨{ auditorLevel := auditorLevel, certificate := hCertificate },
      tower.strictAscent hCertificate⟩

/-- A complete same-level inventory certificate is rejected by strict ascent. -/
theorem same_level_complete_audit_rejected
    (tower : FiniteAuditTower) (level : Nat) :
    ¬ tower.certifiesCompleteInventory level level := by
  intro hCertificate
  exact (Nat.lt_irrefl level) (tower.strictAscent hCertificate)

/-- The top level has no complete inventory certifier internal to the same
finite tower.  Any certificate would have to be both above and at most the top. -/
theorem top_has_no_internal_complete_certifier
    (tower : FiniteAuditTower) :
    ¬ ∃ auditorLevel,
      tower.certifiesCompleteInventory tower.topLevel auditorLevel := by
  intro hCertificate
  rcases hCertificate with ⟨auditorLevel, hAudit⟩
  have hHigher : tower.topLevel < auditorLevel := tower.strictAscent hAudit
  have hBounded : auditorLevel ≤ tower.topLevel :=
    (tower.certificateInBounds hAudit).2
  exact (Nat.not_lt_of_ge hBounded) hHigher

/-- The top inventory therefore has no proof-bearing internal certificate. -/
theorem top_inventory_has_no_internal_certificate
    (tower : FiniteAuditTower) (entries : List Receipt) :
    ¬ Nonempty
      (CompleteInventoryCertificate tower (tower.topInventory entries)) := by
  intro hCertificate
  rcases hCertificate with ⟨certificate⟩
  exact tower.top_has_no_internal_complete_certifier
    ⟨certificate.auditorLevel, certificate.certificate⟩

/-- Add one strictly higher level.  The new level audits every old level, while
all old certificates remain present. -/
def oneLevelExtension (tower : FiniteAuditTower) : FiniteAuditTower where
  topLevel := Nat.succ tower.topLevel
  certifiesCompleteInventory := fun subjectLevel auditorLevel =>
    tower.certifiesCompleteInventory subjectLevel auditorLevel ∨
      (subjectLevel ≤ tower.topLevel ∧ auditorLevel = Nat.succ tower.topLevel)
  certificateInBounds := by
    intro subjectLevel auditorLevel hCertificate
    rcases hCertificate with hOld | hNew
    · have hBounds := tower.certificateInBounds hOld
      exact
        ⟨Nat.le_trans hBounds.1 (Nat.le_succ tower.topLevel),
          Nat.le_trans hBounds.2 (Nat.le_succ tower.topLevel)⟩
    · rcases hNew with ⟨hSubject, hAuditor⟩
      subst auditorLevel
      exact
        ⟨Nat.le_trans hSubject (Nat.le_succ tower.topLevel),
          Nat.le_refl (Nat.succ tower.topLevel)⟩
  strictAscent := by
    intro subjectLevel auditorLevel hCertificate
    rcases hCertificate with hOld | hNew
    · exact tower.strictAscent hOld
    · rcases hNew with ⟨hSubject, hAuditor⟩
      subst auditorLevel
      exact Nat.lt_succ_of_le hSubject
  lowerCoverage := by
    intro subjectLevel hSubject
    exact
      ⟨Nat.succ tower.topLevel,
        Or.inr ⟨Nat.le_of_lt_succ hSubject, rfl⟩⟩

/-- Every old certificate remains valid after adjoining the new level. -/
theorem oneLevelExtension_preserves_old_certificate
    (tower : FiniteAuditTower) {subjectLevel auditorLevel : Nat}
    (hCertificate :
      tower.certifiesCompleteInventory subjectLevel auditorLevel) :
    (tower.oneLevelExtension).certifiesCompleteInventory
      subjectLevel auditorLevel :=
  Or.inl hCertificate

/-- The new level provides the canonical escape certificate for the old top. -/
theorem oneLevelExtension_certifies_old_top
    (tower : FiniteAuditTower) :
    (tower.oneLevelExtension).certifiesCompleteInventory
      tower.topLevel (Nat.succ tower.topLevel) :=
  Or.inr ⟨Nat.le_refl tower.topLevel, rfl⟩

/-- A proof-bearing certificate for the old top inventory after one strict
level extension. -/
def oneLevelExtensionCertificate
    (tower : FiniteAuditTower) (entries : List Receipt) :
    CompleteInventoryCertificate
      tower.oneLevelExtension (tower.topInventory entries) where
  auditorLevel := Nat.succ tower.topLevel
  certificate := tower.oneLevelExtension_certifies_old_top

/-- A canonical order tower used for exact finite models: every strictly higher
in-range level may audit every lower one. -/
def orderTower (topLevel : Nat) : FiniteAuditTower where
  topLevel := topLevel
  certifiesCompleteInventory := fun subjectLevel auditorLevel =>
    subjectLevel ≤ topLevel ∧
      auditorLevel ≤ topLevel ∧
      subjectLevel < auditorLevel
  certificateInBounds := by
    intro subjectLevel auditorLevel hCertificate
    exact ⟨hCertificate.1, hCertificate.2.1⟩
  strictAscent := by
    intro subjectLevel auditorLevel hCertificate
    exact hCertificate.2.2
  lowerCoverage := by
    intro subjectLevel hLower
    exact
      ⟨topLevel,
        ⟨Nat.le_of_lt hLower, Nat.le_refl topLevel, hLower⟩⟩

end FiniteAuditTower

/-- The complete finite conclusion of BBR-T14. -/
structure ReceiptNonFinalityConclusion
    (tower : FiniteAuditTower) (Receipt : Type u) where
  lowerLevelAuditable :
    ∀ inventory : ReceiptInventory Receipt,
      inventory.level < tower.topLevel →
        ∃ certificate : CompleteInventoryCertificate tower inventory,
          inventory.level < certificate.auditorLevel
  sameLevelRejected :
    ∀ level : Nat,
      ¬ tower.certifiesCompleteInventory level level
  topNotInternallyCertifiable :
    ∀ entries : List Receipt,
      ¬ Nonempty
        (CompleteInventoryCertificate tower (tower.topInventory entries))
  oneLevelExtensionEscape :
    ∀ entries : List Receipt,
      Nonempty
        (CompleteInventoryCertificate
          tower.oneLevelExtension (tower.topInventory entries))

/-- BBR-T14 — Receipt Non-Finality.

In every finite tower satisfying bounded strict ascent and lower-level coverage,
each lower inventory has a higher certifier, no level can completely certify
itself, and the maximal level has no internal complete certifier.  Adjoining one
new higher level certifies the old top. -/
theorem BBR_T14_receipt_non_finality
    (tower : FiniteAuditTower) :
    ReceiptNonFinalityConclusion tower Receipt where
  lowerLevelAuditable := by
    intro inventory hLower
    exact tower.lower_inventory_has_higher_certificate inventory hLower
  sameLevelRejected := by
    intro level
    exact tower.same_level_complete_audit_rejected level
  topNotInternallyCertifiable := by
    intro entries
    exact tower.top_inventory_has_no_internal_certificate entries
  oneLevelExtensionEscape := by
    intro entries
    exact ⟨tower.oneLevelExtensionCertificate entries⟩

end BeforeBirds
