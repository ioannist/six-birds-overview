import LessMore.NoScalarExchange
import LessMore.Toys.QuotientIdentity

/-!
# LessMore.Toys.ExchangeCountermodels

Finite exact countermodels for LDML-T10.

All algebraic collisions use one signature `(*)`, one variable set `{x,y}` and
one declared finite term panel.  The Lean core proves the selected idempotence
law transitions and the abstract impossibility lemmas; exact 548-equation panel
counts are replayed by the deterministic experiment suite.
-/

namespace LessMore.Toys.ExchangeCountermodels

open LessMore
open LessMore.Toys.QuotientIdentity

/-- A four-element source with quotient blocks `{0,1}|{2,3}`.  The quotient is
left-zero, but the source fails idempotence at `z0`. -/
def strictFourMul : Z4 → Z4 → Z4
  | .z0, _ => .z1
  | .z1, _ => .z1
  | .z2, _ => .z2
  | .z3, _ => .z2

/-- The strict four-element source algebra. -/
def strictFourAlg : Algebra.Alg mulSig Z4 where
  interp := fun _ xs => strictFourMul (xs (0 : Fin 2)) (xs (1 : Fin 2))

/-- Pair-collapse onto the two-element left-zero quotient. -/
def pairCollapse : Z4 → Z2
  | .z0 | .z1 => .z0
  | .z2 | .z3 => .z1

/-- The pair-collapse is a homomorphism. -/
def pairCollapseHom : Algebra.AlgHom strictFourAlg twoLeftZeroAlg where
  toFun := pairCollapse
  map_op := by
    intro _ xs
    show pairCollapse (strictFourMul (xs (0 : Fin 2)) (xs (1 : Fin 2))) =
      mulTwo (pairCollapse (xs (0 : Fin 2))) (pairCollapse (xs (1 : Fin 2)))
    cases h0 : xs (0 : Fin 2) <;> cases h1 : xs (1 : Fin 2) <;> rfl

/-- The quotient map is onto. -/
theorem pairCollapse_surjective : Function.Surjective pairCollapse := by
  intro y
  cases y with
  | z0 => exact ⟨Z4.z0, rfl⟩
  | z1 => exact ⟨Z4.z2, rfl⟩

/-- The source fails idempotence. -/
theorem strictFour_not_idempotent : ¬ idemEquation.Holds strictFourAlg := by
  intro h
  have hbad := h (fun _ => Z4.z0)
  cases hbad

/-- The quotient gains the selected idempotence equation. -/
theorem strictFour_idempotence_gain :
    EquationFreed strictFourAlg twoLeftZeroAlg idemEquation := by
  exact ⟨strictFour_not_idempotent, quotient_idempotent⟩

/-- The minimum three-to-two witness also gains the same selected equation. -/
theorem minimalThree_idempotence_gain :
    EquationFreed threeAlg twoLeftZeroAlg idemEquation := by
  exact minimal_nonterminal_law_gain

/-- The left-zero four-to-two quotient gains no equation at all. -/
theorem leftZeroFour_no_gain
    (e : Algebra.Equation mulSig Var) :
    e.Holds (leftZeroAlg Z4) ↔ e.Holds (leftZeroAlg Z2) := by
  exact left_zero_null_full_theory e

/-- The same full-theory null holds for an eight-element left-zero source. -/
theorem leftZeroEight_no_gain
    (e : Algebra.Equation mulSig Var) :
    e.Holds (leftZeroAlg (Fin 8)) ↔ e.Holds (leftZeroAlg Z2) := by
  rw [leftZero_holds_iff_leftmost_eq (0 : Fin 8) (1 : Fin 8) (by decide) e]
  rw [leftZero_holds_iff_leftmost_eq Z2.z0 Z2.z1 (by intro h; cases h) e]

/-- Three witnesses sufficient for the scalar-collision theorems. -/
inductive ExchangeWitness where
  | strict4
  | null4
  | minimal3
  deriving DecidableEq

/-- Boolean-predicate loss counts from the declared interface panel. -/
def lossCount : ExchangeWitness → Nat
  | .strict4 => 12
  | .null4 => 12
  | .minimal3 => 4

/-- Newly identified unordered carrier-pair counts. -/
def addedCount : ExchangeWitness → Nat
  | .strict4 => 2
  | .null4 => 2
  | .minimal3 => 1

/-- Newly valid equation counts in the frozen 550-term binary panel. -/
def panelGainCount : ExchangeWitness → Nat
  | .strict4 => 548
  | .null4 => 0
  | .minimal3 => 548

/-- Equal loss and equal added-identification count, but unequal law gain. -/
theorem same_loss_added_different_gain :
    lossCount .strict4 = lossCount .null4 ∧
    addedCount .strict4 = addedCount .null4 ∧
    panelGainCount .strict4 ≠ panelGainCount .null4 := by
  decide

/-- No exact loss-only scalar rate explains the declared witness class. -/
theorem no_loss_only_exchange_rate :
    ¬ GainDeterminedByLoss lossCount panelGainCount := by
  exact not_gainDeterminedByLoss_of_collision
    lossCount panelGainCount .strict4 .null4 (by rfl) (by decide)

/-- Even loss plus merged-pair count does not determine panel law gain. -/
theorem no_loss_added_exchange_rate :
    ¬ GainDeterminedByLossAdded lossCount addedCount panelGainCount := by
  exact not_gainDeterminedByLossAdded_of_collision
    lossCount addedCount panelGainCount .strict4 .null4
    (by rfl) (by rfl) (by decide)

/-- Equal selected law gain can be obtained with different distinction loss. -/
theorem same_gain_different_loss :
    panelGainCount .minimal3 = panelGainCount .strict4 ∧
    lossCount .minimal3 ≠ lossCount .strict4 := by
  decide

/-- There is no inverse exact rate from selected gain count to loss count. -/
theorem no_gain_only_inverse_rate :
    ¬ LossDeterminedByGain lossCount panelGainCount := by
  exact not_lossDeterminedByGain_of_collision
    lossCount panelGainCount .minimal3 .strict4 (by rfl) (by decide)

/-- One newly identified pair already suffices for strict selected law gain. -/
theorem one_identification_strict_gain :
    addedCount .minimal3 = 1 ∧
    panelGainCount .minimal3 = 548 ∧
    EquationFreed threeAlg twoLeftZeroAlg idemEquation := by
  exact ⟨rfl, rfl, minimalThree_idempotence_gain⟩

end LessMore.Toys.ExchangeCountermodels
