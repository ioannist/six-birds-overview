import EffectiveReceipts.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace EffectiveReceipts.Encoding
/-- Finite sets use their binary membership mask, not an ambient finite universe. -/
def finiteSetCode (s : Finset Nat) : Nat := s.sum (fun n => (2 : Nat)^n)

/-- Lists retain order and repetition; zero encodes the empty list. -/
def listCode : List Nat → Nat
  | [] => 0
  | a::rest => 1 + Nat.pair a (listCode rest)

def ruleCode (r : Rule) : Nat := Nat.pair (finiteSetCode r.premises) r.conclusion

theorem listCode_nil : listCode [] = 0 := rfl
end EffectiveReceipts.Encoding
