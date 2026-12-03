import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Pairing

/-! Phase-0 core types. No countability, totality, closure or effective completeness is assumed. -/
namespace EffectiveReceipts
abbrev Record := Nat
abbrev RuleRelation := Finset Record → Record → Prop
abbrev SeedSet := Set Record
abbrev Oracle := Nat → Bool
abbrev SourceId := Nat
abbrev RuleId := Nat

/-- True membership is encoded as one; zero is nonmembership. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Even queries use A, odd queries use B. -/
def oracleJoin (A B : Oracle) : Oracle :=
  fun n => if n % 2 = 0 then A (n / 2) else B (n / 2)

structure Rule where
  premises : Finset Record
  conclusion : Record

/-- Sourced syntax retains an order/multiplicity forgotten by the semantic premise set. -/
structure RuleOccurrence where
  ruleId : RuleId
  orderedPremises : List Record
  conclusion : Record
  source : SourceId
  sourceVersion : Nat

/-- This is syntax erasure only, not an admission or public-credit certificate. -/
def RuleOccurrence.erase (r : RuleOccurrence) : Rule :=
  ⟨r.orderedPremises.toFinset, r.conclusion⟩

theorem ruleOccurrence_erasure_conclusion (r : RuleOccurrence) :
    r.erase.conclusion = r.conclusion := rfl

theorem bit_true : bit true = 1 := rfl
theorem bit_false : bit false = 0 := rfl
end EffectiveReceipts
