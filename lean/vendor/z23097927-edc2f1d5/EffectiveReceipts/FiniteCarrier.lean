import EffectiveReceipts.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace EffectiveReceipts
universe u
variable {α : Type u} [DecidableEq α]

/-- At most |U|-|a(0)| strict increases for an increasing chain in a finite carrier.
The bound concerns synchronous semantic rounds, not evaluator runtime. -/
theorem finite_chain_plateau_bound (a : Nat → Finset α) (U : Finset α)
    (hm : ∀ n, a n ⊆ a (n+1)) (hb : ∀ n, a n ⊆ U) :
    ∃ n ≤ U.card - (a 0).card, a (n+1) = a n := by
  by_contra h
  have hneq : ∀ n ≤ U.card - (a 0).card, a n ≠ a (n+1) := by
    intro n hn he
    exact h ⟨n, hn, he.symm⟩
  have growth : ∀ k, k ≤ U.card - (a 0).card + 1 →
      (a 0).card + k ≤ (a k).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hk' : k ≤ U.card - (a 0).card := by omega
        have hprev := ih (by omega)
        have hlt : (a k).card < (a (k+1)).card := by
          by_contra hnlt
          have he := Finset.eq_of_subset_of_card_le (hm k) (by omega)
          exact hneq k hk' he
        omega
  have h0 := Finset.card_le_card (hb 0)
  have hbig := growth (U.card - (a 0).card + 1) (Nat.le_refl _)
  have hcap := Finset.card_le_card (hb (U.card - (a 0).card + 1))
  omega

noncomputable def finiteStage [Fintype α] (G : RuleSystem α) (B : Set α)
    (n : Nat) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => x ∈ stage G B n)

@[simp] theorem mem_finiteStage [Fintype α] (G : RuleSystem α) (B : Set α)
    (n : Nat) (x : α) : x ∈ finiteStage G B n ↔ x ∈ stage G B n := by
  classical
  simp [finiteStage]

theorem finite_stage_stabilizes [Fintype α] (G : RuleSystem α) (B : Set α) :
    ∃ n ≤ Fintype.card α - (finiteStage G B 0).card,
      stage G B (n+1) = stage G B n := by
  classical
  obtain ⟨n, hn, he⟩ := finite_chain_plateau_bound (finiteStage G B) Finset.univ
    (fun k x hx => (mem_finiteStage G B (k+1) x).mpr
      (stage_le_succ G B k ((mem_finiteStage G B k x).mp hx)))
    (fun _ => Finset.subset_univ _)
  refine ⟨n, by simpa only [Finset.card_univ] using hn, ?_⟩
  ext x
  rw [← mem_finiteStage G B (n+1), ← mem_finiteStage G B n, he]

end EffectiveReceipts
