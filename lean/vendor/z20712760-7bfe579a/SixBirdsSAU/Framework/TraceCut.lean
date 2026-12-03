import SixBirdsSAU.Framework.Descent

/-!
Finite dependency graphs, and a terminal cut construction for normal-form repair.
This proves the graph-theoretic part only. It does not assert that contracting a
subgraph preserves typed rules, provenance, or the lower answer.
-/

namespace SixBirdsSAU.Framework.TraceCut

structure Trace (n : Nat) where
  edge : Fin n → Fin n → Prop
  earlier : ∀ {a b}, edge a b → a.val < b.val
  visible : Fin n → Prop
  final : Fin n

inductive Reach {n : Nat} (t : Trace n) : Fin n → Fin n → Prop where
  | refl (a) : Reach t a a
  | step {a b c} : t.edge a b → Reach t b c → Reach t a c

theorem Reach.le {n : Nat} {t : Trace n} {a b : Fin n} (h : Reach t a b) :
    a.val ≤ b.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h _ ih => have := t.earlier h; omega

theorem Reach.trans {n : Nat} {t : Trace n} {a b c : Fin n}
    (hab : Reach t a b) (hbc : Reach t b c) : Reach t a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact .step h (ih hbc)

def HiddenAncestor {n : Nat} (t : Trace n) (a : Fin n) : Prop :=
  ¬ t.visible a ∧ Reach t a t.final

theorem bounded_last (n : Nat) (p : Nat → Prop) (hex : ∃ i, i < n ∧ p i) :
    ∃ m, m < n ∧ p m ∧ ∀ i, i < n → p i → i ≤ m := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := hex; omega
  | succ n ih =>
    by_cases hn : p n
    · exact ⟨n, by omega, hn, fun i hi _ => by omega⟩
    · have hex' : ∃ i, i < n ∧ p i := by
        obtain ⟨i, hi, hp⟩ := hex
        have : i ≠ n := by intro e; subst i; exact hn hp
        exact ⟨i, by omega, hp⟩
      obtain ⟨m, hm, hp, hmax⟩ := ih hex'
      refine ⟨m, by omega, hp, ?_⟩
      intro i hi hpi
      have : i ≠ n := by intro e; subst i; exact hn hpi
      exact hmax i (by omega) hpi

theorem last_hidden_ancestor {n : Nat} (t : Trace n)
    (hex : ∃ h, HiddenAncestor t h) :
    ∃ m : Fin n, HiddenAncestor t m ∧
      ∀ h, HiddenAncestor t h → h.val ≤ m.val := by
  let p : Nat → Prop := fun i => ∃ h : Fin n, h.val = i ∧ HiddenAncestor t h
  have hsome : ∃ i, i < n ∧ p i := by
    obtain ⟨h, hh⟩ := hex
    exact ⟨h.val, h.isLt, h, rfl, hh⟩
  obtain ⟨i, hi, hp, hmax⟩ := bounded_last n p hsome
  obtain ⟨m, hm, hhidden⟩ := hp
  refine ⟨m, hhidden, ?_⟩
  intro h hh
  rw [hm]
  exact hmax h.val h.isLt ⟨h, rfl, hh⟩

theorem cross_cut {n : Nat} {t : Trace n} {a b : Fin n} (m : Nat)
    (hab : Reach t a b) (ha : a.val ≤ m) (hb : m < b.val) :
    ∃ u v, Reach t a u ∧ t.edge u v ∧ Reach t v b ∧ u.val ≤ m ∧ m < v.val := by
  induction hab with
  | refl => omega
  | @step a v b hav hvb ih =>
    by_cases hmv : m < v.val
    · exact ⟨a, v, .refl a, hav, hvb, ha, hmv⟩
    · obtain ⟨u, w, hvu, huw, hwb, hu, hw⟩ := ih (by omega) hb
      exact ⟨u, w, .step hav hvu, huw, hwb, hu, hw⟩

/-- The cut after the last hidden ancestor has a wholly visible final suffix.
Every path from the hidden prefix to the final answer crosses this same cut.
-/
theorem terminal_cut {n : Nat} (t : Trace n) (hfinal : t.visible t.final)
    (hex : ∃ h, HiddenAncestor t h) :
    ∃ m : Fin n,
      HiddenAncestor t m ∧ m.val < t.final.val ∧
      (∀ v, m.val < v.val → Reach t v t.final → t.visible v) ∧
      (∀ h, HiddenAncestor t h →
        ∃ u v, Reach t h u ∧ t.edge u v ∧ Reach t v t.final ∧
          u.val ≤ m.val ∧ m.val < v.val) := by
  obtain ⟨m, hm, hmax⟩ := last_hidden_ancestor t hex
  have hmfinal : m.val < t.final.val := by
    have hle := hm.2.le
    have hne : m.val ≠ t.final.val := by
      intro e
      have eq : m = t.final := Fin.ext e
      exact hm.1 (eq ▸ hfinal)
    omega
  refine ⟨m, hm, hmfinal, ?_, ?_⟩
  · intro v hmv hv
    by_cases hvis : t.visible v
    · exact hvis
    · have := hmax v ⟨hvis, hv⟩
      omega
  · intro h hh
    exact cross_cut m.val hh.2 (hmax h hh) hmfinal

/-- A first boundary can be followed by more hidden content. -/
def alternating : Trace 4 where
  edge a b := a.val + 1 = b.val
  earlier := by intro a b h; omega
  visible a := a.val = 1 ∨ a.val = 3
  final := 3

theorem first_boundary_has_hidden_successor :
    alternating.visible 1 ∧
    alternating.edge 0 1 ∧
    ¬ alternating.visible 0 ∧
    alternating.edge 1 2 ∧
    ¬ alternating.visible 2 ∧
    Reach alternating 2 alternating.final ∧
    alternating.visible alternating.final := by
  refine ⟨by simp [alternating], rfl, by simp [alternating], rfl,
    by simp [alternating], ?_, Or.inr rfl⟩
  exact .step (b := 3) rfl (.refl 3)

end SixBirdsSAU.Framework.TraceCut
