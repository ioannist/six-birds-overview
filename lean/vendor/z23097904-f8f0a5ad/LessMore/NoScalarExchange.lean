import LessMore.Receipts

/-!
# LessMore.NoScalarExchange

Scoped impossibility lemmas for LDML-T10.  They rule out exact scalar rates
based on selected receipt counts.  They do not rule out functions that encode
the entire transition or domain-specific rates under additional structure.
-/

namespace LessMore

/-- The gain count is determined by the loss count on a declared transition
class. -/
def GainDeterminedByLoss {T : Type}
    (loss gain : T → Nat) : Prop :=
  ∃ rate : Nat → Nat, ∀ t : T, gain t = rate (loss t)

/-- The gain count is determined jointly by loss and added-identification
counts. -/
def GainDeterminedByLossAdded {T : Type}
    (loss added gain : T → Nat) : Prop :=
  ∃ rate : Nat → Nat → Nat,
    ∀ t : T, gain t = rate (loss t) (added t)

/-- The loss count is determined by the gain count. -/
def LossDeterminedByGain {T : Type}
    (loss gain : T → Nat) : Prop :=
  ∃ rate : Nat → Nat, ∀ t : T, loss t = rate (gain t)

/-- Equal loss with unequal gain refutes every loss-only exact exchange rate. -/
theorem not_gainDeterminedByLoss_of_collision {T : Type}
    (loss gain : T → Nat) (a b : T)
    (hloss : loss a = loss b) (hgain : gain a ≠ gain b) :
    ¬ GainDeterminedByLoss loss gain := by
  rintro ⟨rate, hrate⟩
  apply hgain
  calc
    gain a = rate (loss a) := hrate a
    _ = rate (loss b) := by rw [hloss]
    _ = gain b := (hrate b).symm

/-- Even adding a merged-pair count does not help when both selected inputs
collide and the gains differ. -/
theorem not_gainDeterminedByLossAdded_of_collision {T : Type}
    (loss added gain : T → Nat) (a b : T)
    (hloss : loss a = loss b) (hadded : added a = added b)
    (hgain : gain a ≠ gain b) :
    ¬ GainDeterminedByLossAdded loss added gain := by
  rintro ⟨rate, hrate⟩
  apply hgain
  calc
    gain a = rate (loss a) (added a) := hrate a
    _ = rate (loss b) (added b) := by rw [hloss, hadded]
    _ = gain b := (hrate b).symm

/-- Equal gain with unequal loss refutes the inverse scalar exchange rate. -/
theorem not_lossDeterminedByGain_of_collision {T : Type}
    (loss gain : T → Nat) (a b : T)
    (hgain : gain a = gain b) (hloss : loss a ≠ loss b) :
    ¬ LossDeterminedByGain loss gain := by
  rintro ⟨rate, hrate⟩
  apply hloss
  calc
    loss a = rate (gain a) := hrate a
    _ = rate (gain b) := by rw [hgain]
    _ = loss b := (hrate b).symm

end LessMore
