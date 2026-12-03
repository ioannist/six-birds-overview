import SelfCarried.General.C2Adapter
import SelfCarried.Witnesses.W7All
import Mathlib.Tactic

namespace SelfCarried.W7.Three

/-- D1-T4.3: the `(2,3,M)` capacity-one obstruction holds for every
positive third lifetime, not only the checked finite ledger. -/
theorem W7_pinwheel_all_M (M : Nat) (hM : 1 ≤ M) :
    ¬ (scheduler (L23M M) (h23M M hM)).SelfCarried target target := by
  let O := scheduler (L23M M) (h23M M hM)
  intro hcarry
  obtain ⟨ρ, t₀, hsafe⟩ := hcarry
  have hren (k : Nat) (c : Fin 3) : ρ.Renewed k c ↔ c ∈ ρ.fires k := by
    simp [Run.Renewed, Contract.empty, O, scheduler, selfRules]
  have hcap (k : Nat) {a b : Fin 3}
      (ha : a ∈ ρ.fires k) (hb : b ∈ ρ.fires k) : a = b := by
    have hcard : (ρ.fires k).card ≤ 1 :=
      (ρ.admissible k).2 1 rfl
    exact (Finset.card_le_one.mp hcard) a ha b hb
  have hrec : (2 : Fin 3) ∈ ρ.Rec :=
    (ρ.eventually_present_subset_rec target t₀ hsafe) (by decide)
  obtain ⟨j, hj, hr⟩ := ρ.recurrent_renewals 2 hrec (t₀+1)
  have hr' : (2 : Fin 3) ∈ ρ.fires j := (hren j 2).mp hr
  have hsafe0 (t : Nat) (ht : t₀ ≤ t) :
      (0 : Fin 3) ∈ O.present (ρ.states t) :=
    hsafe t ht (by decide)
  have hsafe1 (t : Nat) (ht : t₀ ≤ t) :
      (1 : Fin 3) ∈ O.present (ρ.states t) :=
    hsafe t ht (by decide)
  have hleftWindow : (j-1) + O.lifetime (0 : Fin 3) ≤ j+1 := by
    change (j-1)+2 ≤ j+1
    omega
  obtain ⟨i, hi0, hi1, hri⟩ := ρ.recent_explanation (j-1) (j+1) 0
    hleftWindow (hsafe0 (j+1) (by omega))
  have hiFire : (0 : Fin 3) ∈ ρ.fires i := (hren i 0).mp hri
  have hi : i = j-1 := by
    by_contra hn
    have hieq : i = j := by omega
    subst i
    have heq := hcap j hiFire hr'
    exact (by decide : (0 : Fin 3) ≠ 2) heq
  have hrightWindow : j + O.lifetime (0 : Fin 3) ≤ j+2 := by
    change j+2 ≤ j+2
    omega
  obtain ⟨i', hi'0, hi'1, hri'⟩ := ρ.recent_explanation j (j+2) 0
    hrightWindow (hsafe0 (j+2) (by omega))
  have hi'Fire : (0 : Fin 3) ∈ ρ.fires i' := (hren i' 0).mp hri'
  have hi' : i' = j+1 := by
    by_contra hn
    have hieq : i' = j := by omega
    subst i'
    have heq := hcap j hi'Fire hr'
    exact (by decide : (0 : Fin 3) ≠ 2) heq
  have hqWindow : (j-1) + O.lifetime (1 : Fin 3) ≤ j+2 := by
    change (j-1)+3 ≤ j+2
    omega
  obtain ⟨q, hq0, hq1, hrq⟩ := ρ.recent_explanation (j-1) (j+2) 1
    hqWindow (hsafe1 (j+2) (by omega))
  have hqFire : (1 : Fin 3) ∈ ρ.fires q := (hren q 1).mp hrq
  rcases (by omega : q = j-1 ∨ q = j ∨ q = j+1) with hq | hq | hq
  · rw [hq, ← hi] at hqFire
    have heq := hcap i hqFire hiFire
    exact (by decide : (1 : Fin 3) ≠ 0) heq
  · subst q
    have heq := hcap j hqFire hr'
    exact (by decide : (1 : Fin 3) ≠ 2) heq
  · rw [hq, ← hi'] at hqFire
    have heq := hcap i' hqFire hi'Fire
    exact (by decide : (1 : Fin 3) ≠ 0) heq

end SelfCarried.W7.Three
