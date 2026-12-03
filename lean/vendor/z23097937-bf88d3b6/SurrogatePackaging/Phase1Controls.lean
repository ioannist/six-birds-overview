import SurrogatePackaging.Adapters.Paper3

/-! Exact small witnesses. No homology, matrix, metric-completion, or Phase-2 theorem is built. -/
namespace SurrogatePackaging.Phase1Controls

/-- Zero adjacent distances do not acquire a triangle inequality by being rational. -/
def zeroPath : Dissimilarity (Fin 3) where
  dist x y := if (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) then 1 else 0
  nonnegative := by decide
  symmetric := by decide
  diagonal := by decide

theorem zero_tolerance_nontransitive :
    (zeroPath.threshold Scale.zero).r 0 1 ∧
    (zeroPath.threshold Scale.zero).r 1 2 ∧
    ¬(zeroPath.threshold Scale.zero).r 0 2 := by
  change (0 : ℚ) ≤ 0 ∧ (0 : ℚ) ≤ 0 ∧ ¬((1 : ℚ) ≤ 0)
  norm_num

def weightedPath : Dissimilarity (Fin 3) where
  dist x y := if x = y then 0 else
    if (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) then 3 else 1
  nonnegative := by decide
  symmetric := by decide
  diagonal := by decide

def oneScale : Scale := ⟨1, by norm_num⟩
def twoScale : Scale := ⟨2, by norm_num⟩

theorem two_steps_not_scale_two :
    Steps (weightedPath.threshold oneScale).r 2 0 2 ∧
    ¬(weightedPath.threshold twoScale).r 0 2 := by
  constructor
  · have h01 : (weightedPath.threshold oneScale).r 0 1 := by
      change (1 : ℚ) ≤ 1
      norm_num
    have h12 : (weightedPath.threshold oneScale).r 1 2 := by
      change (1 : ℚ) ≤ 1
      norm_num
    exact Steps.next (Steps.one h01) h12
  · show ¬((3 : ℚ) ≤ 2)
    norm_num

def eq01 : Tolerance (Fin 3) where
  r x y := (x.val = 2 ↔ y.val = 2)
  refl _ := Iff.rfl
  symm h := h.symm

def eq12 : Tolerance (Fin 3) where
  r x y := (x.val = 0 ↔ y.val = 0)
  refl _ := Iff.rfl
  symm h := h.symm

theorem different_tolerances_comp_not_symmetric :
    relationComp eq01.r eq12.r 0 2 ∧ ¬relationComp eq01.r eq12.r 2 0 := by
  constructor
  · refine ⟨1, ?_, ?_⟩
    · change ((0 : Nat) = 2 ↔ (1 : Nat) = 2)
      omega
    · change ((1 : Nat) = 0 ↔ (2 : Nat) = 0)
      omega
  · rintro ⟨y, hy, hz⟩
    fin_cases y <;> simp [eq01, eq12] at hy hz

def equalityTwo : Tolerance (Fin 2) where
  r := Eq
  refl _ := rfl
  symm h := h.symm

def onePointSchedule : CriticalSchedule where
  values := {0}
  zero_mem := by simp
  nonnegative a h := by
    have ha : a = 0 := Finset.mem_singleton.mp h
    rw [ha]

def nonTotalDiagram : FiniteNestedDiagram (Fin 2) where
  schedule := onePointSchedule
  stage _ := equalityTwo
  nested _ _ _ _ _ h := h
  tail := TailConvention.constant

def truncatedDiagram : FiniteNestedDiagram (Fin 2) :=
  { nonTotalDiagram with tail := TailConvention.truncated }

theorem truncated_after_last : truncatedDiagram.evaluate oneScale = none := by
  apply FiniteNestedDiagram.truncated_no_extrapolation
  · rfl
  · norm_num [truncatedDiagram, nonTotalDiagram, onePointSchedule,
      CriticalSchedule.lastValue, oneScale]

/-- A constant nontotal tail is not the full threshold diagram of any finite-valued d. -/
theorem equality_tail_not_a_finite_dissimilarity (d : Dissimilarity (Fin 2)) :
    ¬(∀ e : Scale, d.threshold e = equalityTwo) := by
  intro h
  have hfull := d.terminal_threshold_total d.criticalSchedule.last le_rfl (0 : Fin 2) (1 : Fin 2)
  rw [h d.criticalSchedule.last] at hfull
  exact (by decide : ¬((0 : Fin 2) = 1)) hfull

end SurrogatePackaging.Phase1Controls
