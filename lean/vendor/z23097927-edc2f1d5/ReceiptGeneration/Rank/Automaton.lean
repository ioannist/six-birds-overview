import ReceiptGeneration.Rank.Basis

namespace ReceiptGeneration.Rank
universe u

/-- This identity justifies merging equal semantic closure states while retaining
all provider IDs. It is not the false union-of-singleton-closures formula. -/
theorem close_after_close {U : Type u} (G : RuleGrammar U) (B C : U → Prop) (x : U) :
    Closure G (fun y => Closure G B y ∨ C y) x ↔ Closure G (fun y => B y ∨ C y) x := by
  constructor
  · apply RG_T1_least G (fun y => Closure G B y ∨ C y)
      (X := Closure G (fun y => B y ∨ C y))
    · intro y hy
      rcases hy with hb | hc
      · exact closure_mono G (fun _ h => Or.inl h) y hb
      · exact closure_extensive G _ y (Or.inr hc)
    · exact closure_closed G _
  · exact closure_mono G (fun y hy => hy.elim
      (fun h => Or.inl (closure_extensive G B y h)) Or.inr) x

/-- Adding a provider effect after closure depends only on the current closed
state. Equal states have identical answers under every future provider suffix. -/
theorem adjoin_extensional {U : Type u} (G : RuleGrammar U)
    {B B' : U → Prop} (C : U → Prop) (same : ∀ x, B x ↔ B' x) (x : U) :
    Closure G (fun y => B y ∨ C y) x ↔ Closure G (fun y => B' y ∨ C y) x := by
  constructor
  · exact closure_mono G (fun y h => h.elim (fun hb => Or.inl ((same y).mp hb)) Or.inr) x
  · exact closure_mono G (fun y h => h.elim (fun hb => Or.inl ((same y).mpr hb)) Or.inr) x

/-- Independently of implementation, this recursion enumerates each Boolean
include/skip word once. Prefix coefficient invariants in the dossier give the
exact generating-subset polynomials used by the executable automaton. -/
def inclusionWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (inclusionWords n).map (false :: ·) ++ (inclusionWords n).map (true :: ·)

theorem inclusionWords_length (n : Nat) : (inclusionWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [inclusionWords,ih,Nat.pow_succ,Nat.mul_two]

end ReceiptGeneration.Rank
