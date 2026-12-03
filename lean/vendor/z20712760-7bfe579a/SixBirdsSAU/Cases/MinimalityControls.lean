import SixBirdsSAU.Cases.Imaginary

/-!
A larger root-composite realization need not contain, or receive an equivariant
map from, the four-phase minimal carrier. Cardinal minimality alone is weaker
than initiality or generated-core uniqueness.
-/

namespace SixBirdsSAU.Cases.MinimalityControls

open Imaginary

def advance8 (x : Fin 8) : Fin 8 :=
  ⟨(x.val + 1) % 8, Nat.mod_lt _ (by decide)⟩

def shadow8 (x : Fin 8) : Y3 :=
  if x.val % 4 = 0 then .pos else if x.val % 4 = 2 then .neg else .zero

theorem fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
      x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
  simpa only [Fin.ext_iff] using hv

theorem shadow8_surjective : ∀ y, ∃ x, shadow8 x = y := by
  intro y
  cases y
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

def split8 : FactorizationDefect shadow8 (fun x => shadow8 (advance8 x)) :=
  ⟨1, 3, rfl, by decide⟩

theorem advance8_nondescends : ¬ ∃ lower, Descends shadow8 advance8 lower := by
  rintro ⟨lower, h⟩
  exact split8.noFactor ⟨lower, h⟩

theorem advance8_square_descends :
    Descends shadow8 (fun x => advance8 (advance8 x)) lowerReversal := by
  intro x
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem advance8_four_no_fixed (x : Fin 8) :
    advance8 (advance8 (advance8 (advance8 x))) ≠ x := by
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- There is no operation-preserving map C4 → C8, even without injectivity. -/
theorem no_equivariant_four_phase_map :
    ¬ ∃ f : C4 → Fin 8, ∀ x, f (quarterTurn x) = advance8 (f x) := by
  rintro ⟨f, hf⟩
  have hi := hf C4.one
  have hn := hf C4.i
  have hm := hf C4.negOne
  have ho := hf C4.negI
  simp only [quarterTurn] at hi hn hm ho
  apply advance8_four_no_fixed (f C4.one)
  rw [← hi, ← hn, ← hm, ← ho]

def advance5 (x : Fin 5) : Fin 5 :=
  if x.val < 4 then
    ⟨(x.val + 1) % 4, by have := Nat.mod_lt (x.val + 1) (by decide : 0 < 4); omega⟩
  else 4

def shadow5 (x : Fin 5) : Y3 :=
  if x.val < 2 then .pos else if x.val < 4 then .neg else .zero

theorem fin5_cases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
  simpa only [Fin.ext_iff] using hv

theorem shadow5_surjective : ∀ y, ∃ x, shadow5 x = y := by
  intro y
  cases y
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨0, rfl⟩

def split5 : FactorizationDefect shadow5 (fun x => shadow5 (advance5 x)) :=
  ⟨0, 1, rfl, by decide⟩

theorem advance5_nondescends : ¬ ∃ lower, Descends shadow5 advance5 lower := by
  rintro ⟨lower, h⟩
  exact split5.noFactor ⟨lower, h⟩

theorem advance5_square_descends :
    Descends shadow5 (fun x => advance5 (advance5 x)) lowerReversal := by
  intro x
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shadow5_zero_unique (x : Fin 5) (h : shadow5 x = Y3.zero) : x = 4 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
  · change Y3.pos = Y3.zero at h
    cases h
  · change Y3.pos = Y3.zero at h
    cases h
  · change Y3.neg = Y3.zero at h
    cases h
  · change Y3.neg = Y3.zero at h
    cases h
  · rfl

theorem quarterTurn_no_fixed (x : C4) : quarterTurn x ≠ x := by
  cases x <;> decide

/-- A fixed zero state excludes even a non-surjective equivariant map to C4. -/
theorem no_five_to_four_phase_map :
    ¬ ∃ f : Fin 5 → C4, ∀ x, f (advance5 x) = quarterTurn (f x) := by
  rintro ⟨f, hf⟩
  have h : f 4 = quarterTurn (f 4) := hf 4
  exact quarterTurn_no_fixed (f 4) h.symm

/-- The reverse map is impossible if it preserves the declared shadow. -/
theorem no_four_to_five_shadow_map :
    ¬ ∃ f : C4 → Fin 5,
      (∀ x, shadow5 (f x) = realShadow x) ∧
      (∀ x, f (quarterTurn x) = advance5 (f x)) := by
  rintro ⟨f, shadow, equivariant⟩
  have hi : f C4.i = 4 := shadow5_zero_unique (f C4.i) (shadow C4.i)
  have hn : f C4.negOne = 4 := by
    simpa [quarterTurn, hi, advance5] using equivariant C4.i
  have h := shadow C4.negOne
  rw [hn] at h
  change Y3.zero = Y3.neg at h
  cases h

end SixBirdsSAU.Cases.MinimalityControls
