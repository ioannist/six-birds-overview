import AccessRank.Witnesses.Access
import Mathlib.Tactic

namespace AccessRank.Witnesses

noncomputable local instance : DecidableEq (Module.Dual ℚ (Fin 2 → ℚ)) := Classical.decEq _

/-- W-D2-6: for stages `0` through `49` only `x` is admitted; at stage
`50`, `y` is adjoined. The finite family records probe kinds, so repeated
occurrences of `x` do not change its span. -/
noncomputable def plateauFamily (k : ℕ) : Finset (Module.Dual ℚ (Fin 2 → ℚ)) := by
  classical
  exact if k < 50 then {xProbe} else {xProbe, yProbe}

/-- W-D2-6: the access rank stays one for fifty stages and becomes two at
the next stage. -/
theorem WD2_6_long_plateau :
    (∀ k < 50, Module.finrank ℚ
      (Submodule.span ℚ (plateauFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ)))) = 1) ∧
    Module.finrank ℚ
      (Submodule.span ℚ (plateauFamily 50 : Set (Module.Dual ℚ (Fin 2 → ℚ)))) = 2 := by
  constructor
  · intro k hk
    have h : (plateauFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ))) = {xProbe} := by
      simp [plateauFamily, hk]
    rw [h, finrank_span_singleton xProbe_ne_zero]
  · have h : Submodule.span ℚ
        (plateauFamily 50 : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
        coordinatePresentation.accessSpace := by
      have hrange : Set.range coordinatePresentation.probes =
          ({xProbe, yProbe} : Set (Module.Dual ℚ (Fin 2 → ℚ))) := by
        ext p
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [coordinatePresentation]
        · intro hp
          rcases Set.mem_insert_iff.mp hp with hx | hy
          · subst p
            exact ⟨(show coordinatePresentation.Probe from (0 : Fin 2)),
              by simp [coordinatePresentation]⟩
          · subst p
            exact ⟨(show coordinatePresentation.Probe from (1 : Fin 2)),
              by simp [coordinatePresentation]⟩
      simp [LinearAccess.accessSpace, plateauFamily, hrange]
    rw [h, coordinate_accessSpace_top, finrank_top, Subspace.dual_finrank_eq]
    simp

/-- W-D2-6: no fixed map on access subspaces generates this sequence,
because the same one-dimensional span has two different next spans. -/
theorem WD2_6_not_span_determined :
    ¬ ∃ Φ : Submodule ℚ (Module.Dual ℚ (Fin 2 → ℚ)) →
        Submodule ℚ (Module.Dual ℚ (Fin 2 → ℚ)),
      ∀ k, Submodule.span ℚ
          (plateauFamily (k + 1) : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
        Φ (Submodule.span ℚ
          (plateauFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ)))) := by
  rintro ⟨Φ, hΦ⟩
  have hsame : plateauFamily 0 = plateauFamily 49 := by
    simp [plateauFamily]
  have heq : Submodule.span ℚ
      (plateauFamily 1 : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
      Submodule.span ℚ
      (plateauFamily 50 : Set (Module.Dual ℚ (Fin 2 → ℚ))) := by
    calc
      _ = Φ (Submodule.span ℚ
          (plateauFamily 0 : Set (Module.Dual ℚ (Fin 2 → ℚ)))) := hΦ 0
      _ = Φ (Submodule.span ℚ
          (plateauFamily 49 : Set (Module.Dual ℚ (Fin 2 → ℚ)))) := by rw [hsame]
      _ = _ := (hΦ 49).symm
  have h1 := WD2_6_long_plateau.1 1 (by omega)
  have h2 := WD2_6_long_plateau.2
  rw [heq] at h1
  omega

/-- W-D2-6: the declared shift sends a state `(x,y)` to `(y,0)`. On row
probes, precomposition sends `x` to `y` and `y` to zero. -/
def krylovShift : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 1, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

theorem x_comp_krylovShift : xProbe.comp krylovShift = yProbe := by
  apply LinearMap.ext
  intro v
  rfl

theorem y_comp_krylovShift : yProbe.comp krylovShift = 0 := by
  apply LinearMap.ext
  intro v
  rfl

/-- The first five cumulative Krylov probe families generated from `x` by
the fixed shift; zero is retained as a generated probe after stage two. -/
noncomputable def krylovFamily (k : ℕ) : Finset (Module.Dual ℚ (Fin 2 → ℚ)) := by
  classical
  exact if k = 0 then {xProbe} else if k = 1 then {xProbe, yProbe} else
    {xProbe, yProbe, 0}

/-- The displayed finite families obey the exact D2-D9 Krylov update for
the single fixed shift. -/
theorem krylovFamily_evolves (k : ℕ) :
    krylovFamily (k + 1) = krylovFamily k ∪
      (krylovFamily k).image (fun ℓ => ℓ.comp krylovShift) := by
  classical
  by_cases h0 : k = 0
  · subst k
    simp [krylovFamily, x_comp_krylovShift]
  · by_cases h1 : k = 1
    · subst k
      simp [krylovFamily, x_comp_krylovShift, y_comp_krylovShift]
    · have hk : 2 ≤ k := by omega
      have hks : k + 1 ≠ 0 ∧ k + 1 ≠ 1 := by omega
      simp [krylovFamily, h0, h1,
        x_comp_krylovShift, y_comp_krylovShift]

theorem span_xy_top :
    Submodule.span ℚ ({xProbe, yProbe} : Set (Module.Dual ℚ (Fin 2 → ℚ))) = ⊤ := by
  apply top_unique
  rw [← coordinate_accessSpace_top]
  change coordinatePresentation.accessSpace ≤ _
  apply Submodule.span_le.mpr
  rintro f ⟨i, rfl⟩
  fin_cases i
  · change xProbe ∈ Submodule.span ℚ ({xProbe, yProbe} : Set _)
    exact Submodule.subset_span (by simp)
  · change yProbe ∈ Submodule.span ℚ ({xProbe, yProbe} : Set _)
    exact Submodule.subset_span (by simp)

/-- W-D2-6 claim 2: the first five cumulative Krylov families under the
fixed shift have access ranks `1,2,2,2,2`. -/
theorem WD2_6_krylov_ranks :
    (List.range 5).map (fun k => Module.finrank ℚ
      (Submodule.span ℚ (krylovFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ))))) =
      [1, 2, 2, 2, 2] := by
  have h0 : Module.finrank ℚ
      (Submodule.span ℚ (krylovFamily 0 : Set (Module.Dual ℚ (Fin 2 → ℚ)))) = 1 := by
    have h : Module.finrank ℚ (ℚ ∙ xProbe) = 1 :=
      finrank_span_singleton xProbe_ne_zero
    have hset : (krylovFamily 0 : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
        {xProbe} := by simp [krylovFamily]
    rw [hset]
    exact h
  have hpos (k : ℕ) (hk : 0 < k) : Module.finrank ℚ
      (Submodule.span ℚ (krylovFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ)))) = 2 := by
    have hs : Submodule.span ℚ
        (krylovFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
        Submodule.span ℚ ({xProbe, yProbe} : Set (Module.Dual ℚ (Fin 2 → ℚ))) := by
      by_cases h1 : k = 1
      · subst k
        simp [krylovFamily]
      · have hk0 : k ≠ 0 := by omega
        have hset : (krylovFamily k : Set (Module.Dual ℚ (Fin 2 → ℚ))) =
            insert 0 ({xProbe, yProbe} : Set (Module.Dual ℚ (Fin 2 → ℚ))) := by
          simp only [krylovFamily, if_neg hk0, if_neg h1, Finset.coe_insert,
            Finset.coe_singleton]
          ext z
          simp [or_comm, or_assoc]
        rw [hset, Submodule.span_insert_zero]
    rw [hs, span_xy_top, finrank_top, Subspace.dual_finrank_eq]
    simp
  simp [List.range_succ, h0, hpos]

end AccessRank.Witnesses
