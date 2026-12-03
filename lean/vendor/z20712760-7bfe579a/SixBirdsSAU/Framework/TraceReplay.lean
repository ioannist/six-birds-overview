import SixBirdsSAU.Framework.TraceCut

/-!
Replay across a global cut in a finite dependency graph. The rule-locality
condition concerns incoming data, not the final result. Exact boundary values
preserve the whole suffix, and local audits are preserved separately. Audits
depending on discarded provenance require an additional bridge.
-/

namespace SixBirdsSAU.Framework.TraceCut

def CutParent {n : Nat} (t : Trace n) (m : Nat) (u : Fin n) : Prop :=
  u.val ≤ m ∧ ∃ v, m < v.val ∧ t.edge u v ∧ Reach t v t.final

structure LocalRules {n : Nat} (t : Trace n) (Value : Type u) where
  evaluate : Fin n → (Fin n → Value) → Value
  localRule : ∀ v old replacement,
    (∀ u, t.edge u v → old u = replacement u) →
    evaluate v old = evaluate v replacement

def SuffixRun {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (m : Nat) (values : Fin n → Value) : Prop :=
  ∀ v, m < v.val → Reach t v t.final → values v = rules.evaluate v values

/-- The continuation exists: evaluate its nodes in topological order. -/
theorem exists_replay {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (m : Nat) (seed : Fin n → Value) :
    ∃ replacement : Fin n → Value,
      (∀ u, u.val ≤ m → replacement u = seed u) ∧
      SuffixRun rules m replacement := by
  have build : ∀ k, ∃ values : Fin n → Value,
      (∀ u, u.val ≤ m → values u = seed u) ∧
      (∀ u, u.val < k → m < u.val → values u = rules.evaluate u values) := by
    intro k
    induction k with
    | zero => exact ⟨seed, fun _ _ => rfl, fun u h => by omega⟩
    | succ k ih =>
      obtain ⟨values, retained, completed⟩ := ih
      by_cases hk : k < n
      · by_cases hmk : m < k
        · let v : Fin n := ⟨k, hk⟩
          let next : Fin n → Value := fun u =>
            if u = v then rules.evaluate v values else values u
          have unchanged : ∀ u, u ≠ v → next u = values u := by
            intro u h
            simp [next, h]
          have earlierUnchanged : ∀ u, u.val ≤ k →
              rules.evaluate u values = rules.evaluate u next := by
            intro u hu
            apply rules.localRule
            intro a hau
            have ha := t.earlier hau
            have hne : a ≠ v := by
              intro h
              have : a.val = k := congrArg Fin.val h
              omega
            exact (unchanged a hne).symm
          refine ⟨next, ?_, ?_⟩
          · intro u hu
            have hne : u ≠ v := by
              intro h
              have : u.val = k := congrArg Fin.val h
              omega
            exact (unchanged u hne).trans (retained u hu)
          · intro u hu hmu
            by_cases huv : u = v
            · subst u
              have hn : next v = rules.evaluate v values := by simp [next]
              exact hn.trans (earlierUnchanged v (by simp [v]))
            · have hval : u.val ≠ k := by
                intro h
                exact huv (Fin.ext h)
              exact (unchanged u huv).trans
                ((completed u (by omega) hmu).trans (earlierUnchanged u (by omega)))
        · refine ⟨values, retained, ?_⟩
          intro u hu hmu
          exact completed u (by omega) hmu
      · refine ⟨values, retained, ?_⟩
        intro u _ hmu
        exact completed u (by have := u.isLt; omega) hmu
  obtain ⟨values, retained, completed⟩ := build n
  exact ⟨values, retained, fun u _ _ => completed u u.isLt (by assumption)⟩

theorem suffix_replay {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (m : Nat) (old replacement : Fin n → Value)
    (oldRun : SuffixRun rules m old) (replacementRun : SuffixRun rules m replacement)
    (boundary : ∀ u, CutParent t m u → old u = replacement u) :
    ∀ v, m < v.val → Reach t v t.final → old v = replacement v := by
  have inductionClaim : ∀ k, ∀ v : Fin n, v.val = k → m < v.val →
      Reach t v t.final → old v = replacement v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v hk hmv hv
      rw [oldRun v hmv hv, replacementRun v hmv hv]
      apply rules.localRule
      intro u huv
      by_cases hmu : m < u.val
      · have earlier := t.earlier huv
        exact ih u.val (by omega) u rfl hmu (.step huv hv)
      · exact boundary u ⟨by omega, v, hmv, huv, hv⟩
  intro v hmv hv
  exact inductionClaim v.val v rfl hmv hv

theorem final_replay {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (m : Nat) (old replacement : Fin n → Value)
    (oldRun : SuffixRun rules m old) (replacementRun : SuffixRun rules m replacement)
    (boundary : ∀ u, CutParent t m u → old u = replacement u)
    (hfinal : m < t.final.val) : old t.final = replacement t.final :=
  suffix_replay rules m old replacement oldRun replacementRun boundary
    t.final hfinal (.refl t.final)

/-- Matching cut inputs suffice to construct a continuation with the same output. -/
theorem replay_from_boundary {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (m : Nat) (old seed : Fin n → Value)
    (oldRun : SuffixRun rules m old)
    (boundary : ∀ u, CutParent t m u → old u = seed u)
    (hfinal : m < t.final.val) :
    ∃ replacement, SuffixRun rules m replacement ∧
      old t.final = replacement t.final := by
  obtain ⟨replacement, retained, run⟩ := exists_replay rules m seed
  refine ⟨replacement, run, final_replay rules m old replacement oldRun run ?_ hfinal⟩
  intro u hu
  exact (boundary u hu).trans (retained u hu.1).symm

structure LocalAudit {n : Nat} (t : Trace n) (Value : Type u) where
  passes : Fin n → (Fin n → Value) → Prop
  localCheck : ∀ v old replacement,
    old v = replacement v →
    (∀ u, t.edge u v → old u = replacement u) →
    (passes v old ↔ passes v replacement)

theorem suffix_audit_replay {n : Nat} {t : Trace n} {Value : Type u}
    (rules : LocalRules t Value) (audit : LocalAudit t Value)
    (m : Nat) (old replacement : Fin n → Value)
    (oldRun : SuffixRun rules m old) (replacementRun : SuffixRun rules m replacement)
    (boundary : ∀ u, CutParent t m u → old u = replacement u) :
    ∀ v, m < v.val → Reach t v t.final → (audit.passes v old ↔ audit.passes v replacement) := by
  intro v hmv hv
  apply audit.localCheck
  · exact suffix_replay rules m old replacement oldRun replacementRun boundary v hmv hv
  · intro u huv
    by_cases hmu : m < u.val
    · exact suffix_replay rules m old replacement oldRun replacementRun boundary
        u hmu (.step huv hv)
    · exact boundary u ⟨by omega, v, hmv, huv, hv⟩

end SixBirdsSAU.Framework.TraceCut
