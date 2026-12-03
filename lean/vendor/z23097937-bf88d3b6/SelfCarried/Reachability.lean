import SelfCarried.Rules
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

theorem mem_G_iff_oneStep (Q : Rules C R) (S : Finset C) (x : C) :
    x ∈ Q.G S ↔ x ∈ EffectiveReceipts.oneStep Q.declaredP12 (↑S : Set C) := by
  simp only [Rules.G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    EffectiveReceipts.oneStep, Set.mem_setOf_eq, Rules.declaredP12]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Q.premises r, ⟨r, rfl, rfl⟩, fun _ h => hr h⟩
  · rintro ⟨F, ⟨r, rfl, rfl⟩, hF⟩
    exact ⟨r, fun _ h => hF _ h, rfl⟩

theorem mem_Gplus_iff_oneStep (Q : Rules C R) (S : Finset C) (x : C) :
    x ∈ Q.Gplus S ↔ x ∈ EffectiveReceipts.oneStep Q.realizedP12 (↑S : Set C) := by
  simp only [Rules.Gplus, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    EffectiveReceipts.oneStep, Set.mem_setOf_eq, Rules.realizedP12]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Q.realizedPremises r, ⟨r, rfl, rfl⟩, fun _ h => hr h⟩
  · rintro ⟨F, ⟨r, rfl, rfl⟩, hF⟩
    exact ⟨r, fun _ h => hF _ h, rfl⟩

/-- D1-D3/I2: each computable declared stage is exactly P12's stage. -/
theorem Rules.stage_eq_P12 (Q : Rules C R) (B : Finset C) (n : Nat) :
    (↑(Q.stage B n) : Set C) = EffectiveReceipts.stage Q.declaredP12 (↑B : Set C) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      ext x
      simp only [Rules.stage, Finset.mem_coe, Finset.mem_union,
        EffectiveReceipts.stage_succ, EffectiveReceipts.advance, Set.mem_union]
      rw [← ih]
      exact or_congr Iff.rfl (mem_G_iff_oneStep Q (Q.stage B n) x)

/-- D1-D3/I2: each computable realized stage is exactly P12's stage. -/
theorem Rules.stagePlus_eq_P12 (Q : Rules C R) (B : Finset C) (n : Nat) :
    (↑(Q.stagePlus B n) : Set C) = EffectiveReceipts.stage Q.realizedP12 (↑B : Set C) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      ext x
      simp only [Rules.stagePlus, Finset.mem_coe, Finset.mem_union,
        EffectiveReceipts.stage_succ, EffectiveReceipts.advance, Set.mem_union]
      rw [← ih]
      exact or_congr Iff.rfl (mem_Gplus_iff_oneStep Q (Q.stagePlus B n) x)

theorem finite_iterate_plateau (f : Finset C → Finset C)
    (hinfl : ∀ S, S ⊆ f S) (hmono : Monotone f) (B : Finset C) :
    (f^[Fintype.card C + 1]) B = (f^[Fintype.card C]) B := by
  let S : Nat → Finset C := fun n => (f^[n]) B
  have hs (n : Nat) : S (n+1) = f (S n) := by simp [S, Function.iterate_succ_apply']
  have hinc (n : Nat) : S n ⊆ S (n+1) := by rw [hs]; exact hinfl _
  have hplateau (n : Nat) (h : S (n+1) = S n) : ∀ k, S (n+k) = S n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.add_succ, hs, ih]
        exact (hs n).symm.trans h
  by_contra hn
  have hstrict (n : Nat) (hnle : n ≤ Fintype.card C) : S n ⊂ S (n+1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hinc n, ?_⟩
    intro heq
    have hp := hplateau n heq.symm (Fintype.card C - n)
    have hp' := hplateau n heq.symm (Fintype.card C + 1 - n)
    have e1 : n + (Fintype.card C - n) = Fintype.card C := by omega
    have e2 : n + (Fintype.card C + 1 - n) = Fintype.card C + 1 := by omega
    exact hn (by simpa [S, e1, e2] using hp'.trans hp.symm)
  have hcard : ∀ n, n ≤ Fintype.card C + 1 → n ≤ (S n).card := by
    intro n hnle
    induction n with
    | zero => omega
    | succ n ih =>
        have hs' := Finset.card_lt_card (hstrict n (by omega))
        omega
  have htop : (S (Fintype.card C + 1)).card ≤ Fintype.card C := by
    simpa using Finset.card_le_univ (S (Fintype.card C + 1))
  have := hcard (Fintype.card C + 1) (Nat.le_refl _)
  omega

theorem G_mono (Q : Rules C R) : Monotone (fun S => S ∪ Q.G S) := by
  intro S T hST
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union.mpr (Or.inl (hST h))
  · apply Finset.mem_union.mpr; right
    rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans hST⟩, rfl⟩

theorem Gplus_mono (Q : Rules C R) : Monotone (fun S => S ∪ Q.Gplus S) := by
  intro S T hST
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union.mpr (Or.inl (hST h))
  · apply Finset.mem_union.mpr; right
    rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans hST⟩, rfl⟩

/-- D1-D3: the declared stages have reached their first fixed point by `|C|`. -/
theorem Rules.stage_at_card_plateau (Q : Rules C R) (B : Finset C) :
    Q.stage B (Fintype.card C + 1) = Q.stage B (Fintype.card C) := by
  have h := finite_iterate_plateau (fun S => S ∪ Q.G S)
    (fun S => Finset.subset_union_left) (G_mono Q) B
  have hi : ∀ n, Q.stage B n = ((fun S => S ∪ Q.G S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stage, ih, Function.iterate_succ_apply']
  simpa only [hi] using h

/-- D1-D3: the realized stages have reached their first fixed point by `|C|`. -/
theorem Rules.stagePlus_at_card_plateau (Q : Rules C R) (B : Finset C) :
    Q.stagePlus B (Fintype.card C + 1) = Q.stagePlus B (Fintype.card C) := by
  have h := finite_iterate_plateau (fun S => S ∪ Q.Gplus S)
    (fun S => Finset.subset_union_left) (Gplus_mono Q) B
  have hi : ∀ n, Q.stagePlus B n = ((fun S => S ∪ Q.Gplus S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stagePlus, ih, Function.iterate_succ_apply']
  simpa only [hi] using h

/-- D1-D3: least declared stabilization index `h(B)`. -/
noncomputable def Rules.h (Q : Rules C R) (B : Finset C) : Nat :=
  Nat.find (p := fun n => Q.stage B (n+1) = Q.stage B n)
    ⟨Fintype.card C, Q.stage_at_card_plateau B⟩

/-- D1-D3: least realized stabilization index `h⁺(B)`. -/
noncomputable def Rules.hPlus (Q : Rules C R) (B : Finset C) : Nat :=
  Nat.find (p := fun n => Q.stagePlus B (n+1) = Q.stagePlus B n)
    ⟨Fintype.card C, Q.stagePlus_at_card_plateau B⟩

/-- D1-D3/I2: the finite declared closure equals P12 closure as a set. -/
theorem Rules.reachFinset_eq_Reach (Q : Rules C R) (B : Finset C) :
    (↑(Q.reachFinset B) : Set C) = Q.Reach B := by
  have hplateau := finite_iterate_plateau (fun S => S ∪ Q.G S)
    (fun S => Finset.subset_union_left) (G_mono Q) B
  have hstage : ∀ n, Q.stage B n = ((fun S => S ∪ Q.G S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stage, ih, Function.iterate_succ_apply']
  have hp : Q.stage B (Fintype.card C + 1) = Q.stage B (Fintype.card C) := by
    simpa only [hstage] using hplateau
  ext x
  constructor
  · intro hx
    exact ⟨Fintype.card C, (Q.stage_eq_P12 B _).symm ▸ hx⟩
  · rintro ⟨n, hn⟩
    have hfinal := EffectiveReceipts.stage_plateau_final Q.declaredP12
      (↑B : Set C) (Fintype.card C) (by
        rw [← Q.stage_eq_P12 B _, ← Q.stage_eq_P12 B _, hp])
      (n - Fintype.card C)
    by_cases h : n ≤ Fintype.card C
    · have hh := EffectiveReceipts.stage_mono Q.declaredP12 (↑B : Set C) h hn
      rw [← Q.stage_eq_P12 B _] at hh
      exact hh
    · have he : Fintype.card C + (n - Fintype.card C) = n := by omega
      rw [he] at hfinal
      rw [hfinal] at hn
      rw [← Q.stage_eq_P12 B _] at hn
      exact hn

/-- D1-D3/I2: the finite realized closure equals P12 closure as a set. -/
theorem Rules.reachPlusFinset_eq_ReachPlus (Q : Rules C R) (B : Finset C) :
    (↑(Q.reachPlusFinset B) : Set C) = Q.ReachPlus B := by
  have hplateau := finite_iterate_plateau (fun S => S ∪ Q.Gplus S)
    (fun S => Finset.subset_union_left) (Gplus_mono Q) B
  have hstage : ∀ n, Q.stagePlus B n = ((fun S => S ∪ Q.Gplus S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stagePlus, ih, Function.iterate_succ_apply']
  have hp : Q.stagePlus B (Fintype.card C + 1) = Q.stagePlus B (Fintype.card C) := by
    simpa only [hstage] using hplateau
  ext x
  constructor
  · intro hx
    exact ⟨Fintype.card C, (Q.stagePlus_eq_P12 B _).symm ▸ hx⟩
  · rintro ⟨n, hn⟩
    have hfinal := EffectiveReceipts.stage_plateau_final Q.realizedP12
      (↑B : Set C) (Fintype.card C) (by
        rw [← Q.stagePlus_eq_P12 B _, ← Q.stagePlus_eq_P12 B _, hp])
      (n - Fintype.card C)
    by_cases h : n ≤ Fintype.card C
    · have hh := EffectiveReceipts.stage_mono Q.realizedP12 (↑B : Set C) h hn
      rw [← Q.stagePlus_eq_P12 B _] at hh
      exact hh
    · have he : Fintype.card C + (n - Fintype.card C) = n := by omega
      rw [he] at hfinal
      rw [hfinal] at hn
      rw [← Q.stagePlus_eq_P12 B _] at hn
      exact hn

end SelfCarried
