import EffectiveReceipts.Stages
import EffectiveReceipts.FiniteSupport

namespace EffectiveReceipts
universe u
variable {α : Type u}

/-- The omega union is defined before establishing its closure laws. -/
def closure (G : RuleSystem α) (B : Set α) : Set α :=
  {r | ∃ n, r ∈ stage G B n}

theorem mem_closure_iff_derivable (G : RuleSystem α) (B : Set α) (r : α) :
    r ∈ closure G B ↔ Derivable G B r := (derivable_iff_stage G B r).symm

theorem closure_extensive (G : RuleSystem α) (B : Set α) : B ⊆ closure G B :=
  fun _ hr => ⟨0, hr⟩

theorem closure_mono_data {G H : RuleSystem α} {B C : Set α}
    (hG : RulesLE G H) (hB : B ⊆ C) : closure G B ⊆ closure H C := by
  rintro r ⟨n, hn⟩
  exact ⟨n, stage_mono_data hG hB n hn⟩

theorem closure_mono (G : RuleSystem α) {B C : Set α} (h : B ⊆ C) :
    closure G B ⊆ closure G C := closure_mono_data (fun _ _ hg => hg) h

theorem closure_rules_mono {G H : RuleSystem α} (h : RulesLE G H) (B : Set α) :
    closure G B ⊆ closure H B := closure_mono_data h (fun _ hb => hb)

theorem closure_ruleClosed (G : RuleSystem α) (B : Set α) :
    RuleClosed G (closure G B) := by
  classical
  intro F r hg hp
  let n : {x // x ∈ F} → Nat := fun p => Classical.choose (hp p.val p.property)
  let N := F.attach.sup n
  refine ⟨N+1, Or.inr ⟨F, hg, ?_⟩⟩
  intro x hx
  exact stage_mono G B
    (Finset.le_sup (f := n) (Finset.mem_attach F ⟨x, hx⟩))
    (Classical.choose_spec (hp x hx))

theorem closure_least (G : RuleSystem α) (B : Set α) {X : Set α}
    (hB : B ⊆ X) (hX : RuleClosed G X) : closure G B ⊆ X := by
  intro r hr
  obtain ⟨d⟩ := (mem_closure_iff_derivable G B r).mp hr
  exact d.sound_in_closed hB hX

theorem closure_eq_of_closed (G : RuleSystem α) {X : Set α} (h : RuleClosed G X) :
    closure G X = X :=
  Set.Subset.antisymm (closure_least G X (fun _ hx => hx) h) (closure_extensive G X)

theorem closure_idempotent (G : RuleSystem α) (B : Set α) :
    closure G (closure G B) = closure G B :=
  closure_eq_of_closed G (closure_ruleClosed G B)

theorem closed_iff_closure_eq (G : RuleSystem α) (B : Set α) :
    RuleClosed G B ↔ closure G B = B := by
  constructor
  · exact closure_eq_of_closed G
  · intro h
    rw [← h]
    exact closure_ruleClosed G B

theorem closure_laws (G : RuleSystem α) :
    (∀ B, B ⊆ closure G B) ∧
    (∀ B C, B ⊆ C → closure G B ⊆ closure G C) ∧
    (∀ B, closure G (closure G B) = closure G B) :=
  ⟨closure_extensive G, fun _ _ h => closure_mono G h, closure_idempotent G⟩

theorem closure_eq_intersection (G : RuleSystem α) (B : Set α) (r : α) :
    r ∈ closure G B ↔ ∀ X : Set α, B ⊆ X → RuleClosed G X → r ∈ X := by
  constructor
  · intro hr X hb hc
    exact closure_least G B hb hc hr
  · intro h
    exact h (closure G B) (closure_extensive G B) (closure_ruleClosed G B)

theorem closure_finite_character [DecidableEq α] (G : RuleSystem α) (B : Set α)
    (r : α) : r ∈ closure G B ↔
      ∃ S : Finset α, (↑S : Set α) ⊆ B ∧ r ∈ closure G (↑S : Set α) := by
  constructor
  · intro hr
    obtain ⟨S, hS, hd⟩ := derivable_has_finite_seed_support
      ((mem_closure_iff_derivable G B r).mp hr)
    exact ⟨S, hS, (mem_closure_iff_derivable G (↑S : Set α) r).mpr hd⟩
  · rintro ⟨S, hS, hr⟩
    exact closure_mono G hS hr

/-- No nullary rules and no seeds: cycles cannot bootstrap a derivation. -/
theorem closure_empty_of_no_nullary (G : RuleSystem α)
    (h : ∀ r, ¬G ∅ r) : closure G (∅ : Set α) = ∅ := by
  apply closure_eq_of_closed
  intro F r hg hp
  have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => hp x hx)
  exact False.elim (h r (hf ▸ hg))

end EffectiveReceipts
