import LessMore.Predicates
import LessMore.Repair
import LessMore.Algebra.Terms

/-!
# LessMore.Receipts

A small local receipt calculus for LDML-T9.

The four coordinates are deliberately differently typed.  No addition or
exchange-rate operation is built into the structure.
-/

namespace LessMore

/-- A finite local transition receipt.  Lists are used as explicit finite
panels; the semantics of their entries is supplied by the transition at hand. -/
structure TransitionReceipt (Lost Added Freed Residual : Type) where
  lost : List Lost
  added : List Added
  freed : List Freed
  residual : List Residual

namespace TransitionReceipt

/-- Append two local receipts coordinatewise. -/
def append {L A F R : Type}
    (r s : TransitionReceipt L A F R) : TransitionReceipt L A F R where
  lost := r.lost ++ s.lost
  added := r.added ++ s.added
  freed := r.freed ++ s.freed
  residual := r.residual ++ s.residual

/-- Append-only extension, expressed without any decidable equality. -/
def Extends {L A F R : Type}
    (r s : TransitionReceipt L A F R) : Prop :=
  ∃ dl da df dr,
    s.lost = r.lost ++ dl ∧
    s.added = r.added ++ da ∧
    s.freed = r.freed ++ df ∧
    s.residual = r.residual ++ dr

/-- Coordinatewise append preserves the complete older receipt as a prefix. -/
theorem extends_append_left {L A F R : Type}
    (r s : TransitionReceipt L A F R) : Extends r (append r s) := by
  exact ⟨s.lost, s.added, s.freed, s.residual, rfl, rfl, rfl, rfl⟩

end TransitionReceipt

/-- A Boolean distinction that was available before and is unavailable after. -/
def LostPredicate {X Q₀ Q₁ : Type}
    (q₀ : X → Q₀) (q₁ : X → Q₁) (p : X → Bool) : Prop :=
  BoolDefinableBy q₀ p ∧ ¬ BoolDefinableBy q₁ p

/-- A pair newly identified by an interface transition. -/
def NewIdentification {X Q₀ Q₁ : Type}
    (q₀ : X → Q₀) (q₁ : X → Q₁) (x y : X) : Prop :=
  q₀ x ≠ q₀ y ∧ q₁ x = q₁ y

/-- A pair newly distinguished by an interface transition. -/
def NewDistinction {X Q₀ Q₁ : Type}
    (q₀ : X → Q₀) (q₁ : X → Q₁) (x y : X) : Prop :=
  q₀ x = q₀ y ∧ q₁ x ≠ q₁ y

/-- A named proposition becomes free at the new package exactly when it was
false before and true after. -/
def NewlyFreed (before after : Prop) : Prop := ¬ before ∧ after

/-- Recoverability residual: the old interface does not factor through the new. -/
def RecoverabilityResidual {X Q₀ Q₁ : Type}
    (q₀ : X → Q₀) (q₁ : X → Q₁) : Prop :=
  ¬ FactorsThrough q₁ q₀

/-- Equation-level law gain. -/
def EquationFreed {Sg : Algebra.Signature} {V A B : Type}
    (SA : Algebra.Alg Sg A) (SB : Algebra.Alg Sg B)
    (e : Algebra.Equation Sg V) : Prop :=
  ¬ e.Holds SA ∧ e.Holds SB

/-- Source repair loses no old Boolean predicate. -/
theorem source_repair_no_predicate_loss {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (p : X → Bool) :
    BoolDefinableBy q p → BoolDefinableBy (sourceRepair q F r) p := by
  exact definable_antitone (sourceRepair q F r) q
    (source_repair_retains q F r) p

/-- A split pair becomes an explicitly added distinction in the source repair. -/
theorem source_repair_adds_distinction {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r →
      ∃ x y : X, NewDistinction q (sourceRepair q F r) x y := by
  intro h
  rcases source_repair_strict_of_split q F r h with ⟨x, y, hq, hnew⟩
  exact ⟨x, y, hq, hnew⟩

/-- When the original law was obstructed, source repair makes it newly free. -/
theorem source_repair_frees_law {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R)
    (hnot : ¬ LawDescends q F r) :
    NewlyFreed (LawDescends q F r) (LawDescends (sourceRepair q F r) F r) := by
  exact ⟨hnot, source_repair_lawful q F r⟩

/-- A split pair becomes an explicitly added identification in the target
repair. -/
theorem target_repair_adds_identification {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r →
      ∃ y y' : Y, NewIdentification r (targetRepairMap q F r) y y' := by
  intro h
  rcases target_repair_strict_of_split q F r h with ⟨y, y', hold, hnew⟩
  exact ⟨y, y', hold, hnew⟩

/-- Target repair makes the coarsened target law newly free. -/
theorem target_repair_frees_law {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R)
    (hnot : ¬ LawDescends q F r) :
    NewlyFreed (LawDescends q F r)
      (LawDescends q F (targetRepairMap q F r)) := by
  exact ⟨hnot, target_repair_lawful q F r⟩

/-- Every strict target repair leaves a concrete recoverability residual. -/
theorem target_repair_recoverability_residual {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r → RecoverabilityResidual r (targetRepairMap q F r) := by
  intro hsplit hfactor
  rcases target_repair_strict_of_split q F r hsplit with ⟨y, y', hold, hnew⟩
  have hconstant : FiberConstant (targetRepairMap q F r) r :=
    factorsThrough_implies_fiberConstant (targetRepairMap q F r) r hfactor
  exact hold (hconstant y y' hnew)

/-- A strict target repair also supplies an explicit lost Boolean predicate. -/
theorem target_repair_has_lost_predicate {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r →
      ∃ p : Y → Bool, LostPredicate r (targetRepairMap q F r) p := by
  intro h
  rcases target_repair_strict_of_split q F r h with ⟨y, y', hold, hnew⟩
  exact genuine_merge_has_lost_predicate r (targetRepairMap q F r)
    y y' hnew hold

end LessMore
