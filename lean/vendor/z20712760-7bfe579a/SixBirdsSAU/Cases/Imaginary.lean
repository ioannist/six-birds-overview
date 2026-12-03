import SixBirdsSAU.Cases.Common

namespace SixBirdsSAU
namespace Cases
namespace Imaginary

inductive Y3 where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

inductive C4 where
  | one
  | i
  | negOne
  | negI
  deriving DecidableEq, Repr

open Y3
open C4

def lowerReversal : Y3 → Y3
  | neg => pos
  | zero => zero
  | pos => neg

def quarterTurn : C4 → C4
  | one => i
  | i => negOne
  | negOne => negI
  | negI => one

def realShadow : C4 → Y3
  | one => pos
  | i => zero
  | negOne => neg
  | negI => zero

def halfTurn (x : C4) : C4 :=
  quarterTurn (quarterTurn x)

def SameLayerHalfStep (h : Y3 → Y3) : Prop :=
  ∀ y, h (h y) = lowerReversal y

def splitWitness : FactorizationDefect realShadow (fun x => realShadow (quarterTurn x)) :=
  { left := i, right := negI, sameLower := rfl, splitUpper := by decide }

theorem lem_imag_G_nondescends :
    ¬ ∃ lower : Y3 → Y3, Descends realShadow quarterTurn lower := by
  rintro ⟨lower, h⟩
  have hleft := h i
  have hright := h negI
  have hs : Y3.neg = Y3.pos := hleft.trans hright.symm
  cases hs

theorem lem_imag_G2_descends : Descends realShadow halfTurn lowerReversal := by
  intro x
  cases x <;> rfl

theorem lem_imag_no_same_layer_root : ¬ ∃ h : Y3 → Y3, SameLayerHalfStep h := by
  rintro ⟨h, hh⟩
  cases hneg : h neg <;>
    cases hzero : h zero <;>
    cases hpos : h pos <;>
    have hn := hh neg <;>
    have hz := hh zero <;>
    have hp := hh pos <;>
    simp [lowerReversal, hneg, hzero, hpos] at hn hz hp

/-- At most three points surjecting onto Y3 have no nontrivial shadow fiber. -/
theorem small_surjection_injective {n : Nat} (hn : n ≤ 3) (q : Fin n → Y3)
    (hq : ∀ y, ∃ x, q x = y) : ∀ a b, q a = q b → a = b := by
  obtain ⟨xn, hneg⟩ := hq neg
  obtain ⟨xz, hzero⟩ := hq zero
  obtain ⟨xp, hpos⟩ := hq pos
  have hnz : xn.val ≠ xz.val := by
    intro h
    have e := congrArg q (Fin.ext h)
    rw [hneg, hzero] at e
    cases e
  have hnp : xn.val ≠ xp.val := by
    intro h
    have e := congrArg q (Fin.ext h)
    rw [hneg, hpos] at e
    cases e
  have hzp : xz.val ≠ xp.val := by
    intro h
    have e := congrArg q (Fin.ext h)
    rw [hzero, hpos] at e
    cases e
  have exhaust : ∀ a : Fin n, a = xn ∨ a = xz ∨ a = xp := by
    intro a
    have hv : a.val = xn.val ∨ a.val = xz.val ∨ a.val = xp.val := by omega
    rcases hv with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  intro a b hab
  rcases exhaust a with rfl | rfl | rfl <;>
    rcases exhaust b with rfl | rfl | rfl <;>
    simp_all

theorem finite_cardinal_lower_bound {n : Nat} (q : Fin n → Y3) (G : Fin n → Fin n)
    (hq : ∀ y, ∃ x, q x = y)
    (hG : ¬ ∃ lower : Y3 → Y3, Descends q G lower) : 4 ≤ n := by
  by_cases hbound : 4 ≤ n
  · exact hbound
  apply False.elim
  have hinj := small_surjection_injective (by omega) q hq
  obtain ⟨xn, hneg⟩ := hq neg
  obtain ⟨xz, hzero⟩ := hq zero
  obtain ⟨xp, hpos⟩ := hq pos
  let inverse : Y3 → Fin n := fun y => match y with
    | neg => xn
    | zero => xz
    | pos => xp
  have hright : ∀ y, q (inverse y) = y := by
    intro y
    cases y <;> assumption
  apply hG
  refine ⟨fun y => q (G (inverse y)), ?_⟩
  intro x
  have hx : inverse (q x) = x := hinj _ _ (hright (q x))
  change q (G x) = q (G (inverse (q x)))
  rw [hx]

def phaseIndex : C4 → Fin 4
  | one => 0
  | i => 1
  | negOne => 2
  | negI => 3

def phaseAt (k : Fin 4) : C4 :=
  if k.val = 0 then one else if k.val = 1 then i else if k.val = 2 then negOne else negI

theorem phaseAt_phaseIndex (x : C4) : phaseAt (phaseIndex x) = x := by
  cases x <;> rfl

theorem phaseIndex_phaseAt (k : Fin 4) : phaseIndex (phaseAt k) = k := by
  apply Fin.ext
  simp only [phaseAt]
  split <;> (try split) <;> (try split) <;> simp_all [phaseIndex] <;> omega

theorem realShadow_surjective : ∀ y, ∃ x, realShadow x = y := by
  intro y
  cases y
  · exact ⟨negOne, rfl⟩
  · exact ⟨i, rfl⟩
  · exact ⟨one, rfl⟩

theorem prop_imag_cardinal_minimality :
    (∀ (n : Nat) (q : Fin n → Y3) (G : Fin n → Fin n),
      (∀ y, ∃ x, q x = y) → (¬ ∃ lower, Descends q G lower) → 4 ≤ n) ∧
    (∀ x, phaseAt (phaseIndex x) = x) ∧
    (∀ k, phaseIndex (phaseAt k) = k) ∧
    (∀ y, ∃ x, realShadow x = y) ∧
    (¬ ∃ lower, Descends realShadow quarterTurn lower) ∧
    Descends realShadow halfTurn lowerReversal :=
  ⟨fun _ q G hq hG => finite_cardinal_lower_bound q G hq hG,
    phaseAt_phaseIndex, phaseIndex_phaseAt, realShadow_surjective,
    lem_imag_G_nondescends, lem_imag_G2_descends⟩

theorem prop_imag_strictness_witness :
    ∃ a b : C4, realShadow a = realShadow b ∧ a ≠ b := by
  exact ⟨i, negI, rfl, by decide⟩

structure ImaginaryProfile where
  rootComposite : Framework.ProfileLabel
  strictWitness : ∃ a b : C4, realShadow a = realShadow b ∧ a ≠ b

def rootCompositeProfile : ImaginaryProfile :=
  { rootComposite := Framework.ProfileLabel.RootComp, strictWitness := prop_imag_strictness_witness }

theorem prop_imag_root_composite_profile :
    (¬ ∃ lower, Descends realShadow quarterTurn lower) ∧
      Descends realShadow halfTurn lowerReversal :=
  ⟨lem_imag_G_nondescends, lem_imag_G2_descends⟩

end Imaginary
end Cases
end SixBirdsSAU
