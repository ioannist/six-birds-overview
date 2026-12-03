import QuotientAtlas.Deterministic.StableClosure

/-!
# QuotientAtlas.Deterministic.FiniteTermination

The finite evaluator proves the block-count bound for stable-repair chains. The
lemma below isolates the arithmetic fact used by that proof.
-/

namespace QuotientAtlas.Deterministic

/-- Each successor round strictly lowers a natural-valued measure. -/
def StrictDropTrace (measure : Nat → Nat) (rounds : Nat) : Prop :=
  ∀ i : Nat, i < rounds → measure (i + 1) < measure i

/-- A strictly decreasing natural measure pays for every completed round. -/
theorem strictDropTrace_measure_add_rounds_le
    (measure : Nat → Nat) (rounds : Nat)
    (h : StrictDropTrace measure rounds) :
    measure rounds + rounds ≤ measure 0 := by
  induction rounds with
  | zero => simp
  | succ n ih =>
      have hprefix : StrictDropTrace measure n := by
        intro i hi
        exact h i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hdrop : measure (n + 1) + 1 ≤ measure n :=
        Nat.succ_le_iff.mpr (h n (Nat.lt_succ_self n))
      calc
        measure (Nat.succ n) + Nat.succ n =
            (measure (n + 1) + 1) + n := by
              simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
                Nat.add_left_comm]
        _ ≤ measure n + n := Nat.add_le_add_right hdrop n
        _ ≤ measure 0 := ih hprefix

end QuotientAtlas.Deterministic
