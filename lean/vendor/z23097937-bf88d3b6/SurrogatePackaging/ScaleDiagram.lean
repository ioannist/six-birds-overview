import SurrogatePackaging.CriticalScales

/-! Actual threshold maps; exact critical compression; independently supplied finite diagrams. -/
namespace SurrogatePackaging

namespace Dissimilarity
variable {X : Type}
def thresholdInclusion (d : Dissimilarity X) {e t : Scale} (h : e.val ≤ t.val) :
    ToleranceMap (d.threshold e) (d.threshold t) :=
  ToleranceMap.inclusion (d.threshold_nested h)

@[simp] theorem thresholdInclusion_refl (d : Dissimilarity X) (e : Scale) :
    d.thresholdInclusion (e := e) le_rfl = ToleranceMap.id (d.threshold e) := by
  apply ToleranceMap.ext; intro x; rfl

theorem thresholdInclusion_comp (d : Dissimilarity X) {a b c : Scale}
    (h : a.val ≤ b.val) (k : b.val ≤ c.val) :
    ToleranceMap.comp (d.thresholdInclusion h) (d.thresholdInclusion k) =
      d.thresholdInclusion (le_trans h k) := by
  apply ToleranceMap.ext; intro x; rfl
end Dissimilarity

/-- Values and maps with equations, not truth flags. Maps may act nontrivially in general. -/
structure ToleranceScaleDiagram (X : Type) where
  obj : Scale → Tolerance X
  map : ∀ {e t : Scale}, e.val ≤ t.val → ToleranceMap (obj e) (obj t)
  map_id : ∀ e, map (e := e) le_rfl = ToleranceMap.id (obj e)
  map_comp : ∀ {a b c : Scale} (h : a.val ≤ b.val) (k : b.val ≤ c.val),
    ToleranceMap.comp (map h) (map k) = map (le_trans h k)

def thresholdDiagram {X : Type} (d : Dissimilarity X) : ToleranceScaleDiagram X where
  obj := d.threshold
  map := d.thresholdInclusion
  map_id := d.thresholdInclusion_refl
  map_comp := d.thresholdInclusion_comp

namespace NonexpansiveMap
variable {X Y : Type} {d : Dissimilarity X} {e : Dissimilarity Y}
theorem atScale_natural (f : NonexpansiveMap d e) {s t : Scale} (h : s.val ≤ t.val) :
    ToleranceMap.comp (d.thresholdInclusion h) (f.atScale t) =
      ToleranceMap.comp (f.atScale s) (e.thresholdInclusion h) := by
  apply ToleranceMap.ext; intro x; rfl
end NonexpansiveMap

namespace ShiftedMap
variable {X Y : Type} {d : Dissimilarity X} {e : Dissimilarity Y}
theorem atScale_natural (f : ShiftedMap d e) {s t : Scale} (h : s.val ≤ t.val) :
    ToleranceMap.comp (d.thresholdInclusion h) (f.atScale t) =
      ToleranceMap.comp (f.atScale s)
        (e.thresholdInclusion (Scale.add_mono_right h f.shift)) := by
  apply ToleranceMap.ext; intro x; rfl
end ShiftedMap

namespace Dissimilarity
variable {X : Type} [Fintype X] [DecidableEq X]
def criticalComparison (d : Dissimilarity X) (e : Scale) :
    ToleranceMap (d.threshold e) (d.threshold (d.criticalSchedule.floor e)) where
  toFun := fun x => x
  preserves := fun {x y} h => (d.critical_reconstruction e x y).mp h

def criticalComparisonInv (d : Dissimilarity X) (e : Scale) :
    ToleranceMap (d.threshold (d.criticalSchedule.floor e)) (d.threshold e) :=
  d.thresholdInclusion (d.criticalSchedule.floor_le e)

theorem criticalComparison_inverse (d : Dissimilarity X) (e : Scale) :
    ToleranceMap.comp (d.criticalComparison e) (d.criticalComparisonInv e) =
      ToleranceMap.id (d.threshold e) ∧
    ToleranceMap.comp (d.criticalComparisonInv e) (d.criticalComparison e) =
      ToleranceMap.id (d.threshold (d.criticalSchedule.floor e)) := by
  constructor <;> apply ToleranceMap.ext <;> intro x <;> rfl

theorem criticalComparison_natural (d : Dissimilarity X) {e t : Scale} (h : e.val ≤ t.val) :
    ToleranceMap.comp (d.thresholdInclusion h) (d.criticalComparison t) =
      ToleranceMap.comp (d.criticalComparison e)
        (d.thresholdInclusion (d.criticalSchedule.floor_mono h)) := by
  apply ToleranceMap.ext; intro x; rfl
end Dissimilarity

inductive TailConvention where
  | constant
  | truncated
  deriving DecidableEq, Repr

/-- Independent finite input. Redundant critical times are allowed; nesting is proof data.
A truncated diagram has no meaning beyond its final listed time. -/
structure FiniteNestedDiagram (X : Type) where
  schedule : CriticalSchedule
  stage : {a : ℚ // a ∈ schedule.values} → Tolerance X
  nested : ∀ (a b : {a : ℚ // a ∈ schedule.values}), a.val ≤ b.val →
    ∀ x y, (stage a).r x y → (stage b).r x y
  tail : TailConvention

namespace FiniteNestedDiagram
variable {X : Type}
def InDomain (D : FiniteNestedDiagram X) (e : Scale) : Prop :=
  D.tail = TailConvention.constant ∨ e.val ≤ D.schedule.lastValue

/-- Step value; use evaluate or atInDomain for semantic access under truncation. -/
def stepValue (D : FiniteNestedDiagram X) (e : Scale) : Tolerance X :=
  D.stage ⟨D.schedule.floorValue e, D.schedule.floor_mem e⟩

def evaluate (D : FiniteNestedDiagram X) (e : Scale) : Option (Tolerance X) :=
  if D.tail = TailConvention.constant ∨ e.val ≤ D.schedule.lastValue
  then some (D.stepValue e) else none

def atInDomain (D : FiniteNestedDiagram X) (e : Scale) (_h : D.InDomain e) : Tolerance X :=
  D.stepValue e

def map (D : FiniteNestedDiagram X) {e t : Scale} (he : D.InDomain e)
    (ht : D.InDomain t) (h : e.val ≤ t.val) :
    ToleranceMap (D.atInDomain e he) (D.atInDomain t ht) :=
  ToleranceMap.inclusion
    (D.nested _ _ (D.schedule.floor_mono h))

theorem map_id (D : FiniteNestedDiagram X) (e : Scale) (he : D.InDomain e) :
    D.map he he le_rfl = ToleranceMap.id (D.atInDomain e he) := by
  apply ToleranceMap.ext; intro x; rfl

theorem map_comp (D : FiniteNestedDiagram X) {a b c : Scale}
    (ha : D.InDomain a) (hb : D.InDomain b) (hc : D.InDomain c)
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    ToleranceMap.comp (D.map ha hb hab) (D.map hb hc hbc) =
      D.map ha hc (le_trans hab hbc) := by
  apply ToleranceMap.ext; intro x; rfl

theorem evaluate_defined (D : FiniteNestedDiagram X) (e : Scale) (h : D.InDomain e) :
    D.evaluate e = some (D.atInDomain e h) := by
  simp only [evaluate, atInDomain, InDomain] at *
  exact if_pos h

theorem truncated_no_extrapolation (D : FiniteNestedDiagram X) (e : Scale)
    (ht : D.tail = TailConvention.truncated) (he : D.schedule.lastValue < e.val) :
    D.evaluate e = none := by
  unfold evaluate
  rw [if_neg]
  intro h
  rcases h with hconst | hle
  · rw [ht] at hconst
    contradiction
  · exact (not_le_of_gt he) hle

theorem step_at_critical (D : FiniteNestedDiagram X)
    (a : {a : ℚ // a ∈ D.schedule.values}) :
    D.stepValue ⟨a.val, D.schedule.nonnegative _ a.property⟩ = D.stage a := by
  unfold stepValue
  congr 1
  apply Subtype.ext
  exact D.schedule.floor_at_critical a.property

theorem constant_tail_value (D : FiniteNestedDiagram X) (e : Scale)
    (ht : D.tail = TailConvention.constant) (he : D.schedule.lastValue ≤ e.val) :
    D.evaluate e = some (D.stage ⟨D.schedule.lastValue, D.schedule.last_mem⟩) := by
  unfold evaluate
  rw [if_pos (Or.inl ht)]
  unfold stepValue
  congr 2
  apply Subtype.ext
  exact D.schedule.floor_on_tail e he
end FiniteNestedDiagram

namespace Dissimilarity
variable {X : Type} [Fintype X] [DecidableEq X]
def toFiniteDiagram (d : Dissimilarity X) : FiniteNestedDiagram X where
  schedule := d.criticalSchedule
  stage a := d.threshold ⟨a.val, d.criticalSchedule.nonnegative _ a.property⟩
  nested a b hab := d.threshold_nested hab
  tail := TailConvention.constant

theorem finiteDiagram_reconstructs (d : Dissimilarity X) (e : Scale) :
    d.toFiniteDiagram.evaluate e = some (d.threshold e) := by
  change (if TailConvention.constant = TailConvention.constant ∨
    e.val ≤ d.criticalSchedule.lastValue then
    some (d.threshold (d.criticalSchedule.floor e)) else none) = some (d.threshold e)
  rw [if_pos (Or.inl rfl), d.threshold_eq_critical e]

/-- SPT-T1's critical-scale clause: sorted, distinct values and exact arbitrary-scale evaluation. -/
theorem SPT_T1_critical_scale_realization (d : Dissimilarity X) :
    d.criticalSchedule.sorted.Pairwise (· ≤ ·) ∧
    d.criticalSchedule.sorted.Nodup ∧
    ∀ e : Scale, d.toFiniteDiagram.evaluate e = some (d.threshold e) :=
  ⟨d.criticalSchedule.sorted_pairwise, d.criticalSchedule.sorted_nodup,
    d.finiteDiagram_reconstructs⟩
end Dissimilarity
end SurrogatePackaging
