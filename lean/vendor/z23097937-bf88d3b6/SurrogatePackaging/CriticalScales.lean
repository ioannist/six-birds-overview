import SurrogatePackaging.Morphisms
import Mathlib.Data.Finset.Sort

/-! SPT-T1: finite critical values and a COMPUTED floor, not a supplied selector. -/
namespace SurrogatePackaging

structure CriticalSchedule where
  values : Finset ℚ
  zero_mem : (0 : ℚ) ∈ values
  nonnegative : ∀ a ∈ values, 0 ≤ a

namespace CriticalSchedule

def sorted (s : CriticalSchedule) : List ℚ := s.values.sort (· ≤ ·)
theorem sorted_pairwise (s : CriticalSchedule) : s.sorted.Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _
theorem sorted_nodup (s : CriticalSchedule) : s.sorted.Nodup := Finset.sort_nodup _ _
@[simp] theorem mem_sorted (s : CriticalSchedule) (a : ℚ) : a ∈ s.sorted ↔ a ∈ s.values :=
  Finset.mem_sort _

def active (s : CriticalSchedule) (e : Scale) : Finset ℚ := s.values.filter (· ≤ e.val)
theorem active_nonempty (s : CriticalSchedule) (e : Scale) : (s.active e).Nonempty := by
  exact ⟨0, Finset.mem_filter.mpr ⟨s.zero_mem, e.property⟩⟩
def floorValue (s : CriticalSchedule) (e : Scale) : ℚ := (s.active e).max' (s.active_nonempty e)
theorem floor_active (s : CriticalSchedule) (e : Scale) : s.floorValue e ∈ s.active e :=
  Finset.max'_mem _ _
theorem floor_mem (s : CriticalSchedule) (e : Scale) : s.floorValue e ∈ s.values :=
  (Finset.mem_filter.mp (s.floor_active e)).1
theorem floor_le (s : CriticalSchedule) (e : Scale) : s.floorValue e ≤ e.val :=
  (Finset.mem_filter.mp (s.floor_active e)).2
theorem floor_nonnegative (s : CriticalSchedule) (e : Scale) : 0 ≤ s.floorValue e :=
  s.nonnegative _ (s.floor_mem e)
def floor (s : CriticalSchedule) (e : Scale) : Scale := ⟨s.floorValue e, s.floor_nonnegative e⟩

theorem le_floor (s : CriticalSchedule) (e : Scale) {a : ℚ}
    (ha : a ∈ s.values) (he : a ≤ e.val) : a ≤ s.floorValue e := by
  exact Finset.le_max' (s.active e) a (Finset.mem_filter.mpr ⟨ha, he⟩)

theorem floor_mono (s : CriticalSchedule) {e t : Scale} (h : e.val ≤ t.val) :
    s.floorValue e ≤ s.floorValue t :=
  s.le_floor t (s.floor_mem e) (le_trans (s.floor_le e) h)

theorem floor_at_critical (s : CriticalSchedule) {a : ℚ} (ha : a ∈ s.values) :
    s.floorValue ⟨a, s.nonnegative a ha⟩ = a := by
  apply le_antisymm
  · exact s.floor_le _
  · exact s.le_floor _ ha le_rfl

theorem floor_idempotent (s : CriticalSchedule) (e : Scale) : s.floor (s.floor e) = s.floor e := by
  apply Subtype.ext
  exact s.floor_at_critical (s.floor_mem e)

/-- An interval with no subsequent critical value has exactly the same floor. -/
theorem floor_on_cell (s : CriticalSchedule) {a : ℚ} (ha : a ∈ s.values) (e : Scale)
    (he : a ≤ e.val) (hnext : ∀ b ∈ s.values, a < b → e.val < b) :
    s.floorValue e = a := by
  apply le_antisymm
  · by_contra h
    have hlt : a < s.floorValue e := lt_of_not_ge h
    exact (not_lt_of_ge (s.floor_le e)) (hnext _ (s.floor_mem e) hlt)
  · exact s.le_floor e ha he

def lastValue (s : CriticalSchedule) : ℚ := s.values.max' ⟨0, s.zero_mem⟩
theorem last_mem (s : CriticalSchedule) : s.lastValue ∈ s.values := Finset.max'_mem _ _
def last (s : CriticalSchedule) : Scale := ⟨s.lastValue, s.nonnegative _ s.last_mem⟩
theorem le_last (s : CriticalSchedule) {a : ℚ} (ha : a ∈ s.values) : a ≤ s.lastValue :=
  Finset.le_max' _ _ ha
theorem floor_on_tail (s : CriticalSchedule) (e : Scale) (h : s.lastValue ≤ e.val) :
    s.floorValue e = s.lastValue :=
  le_antisymm (s.le_last (s.floor_mem e)) (s.le_floor e s.last_mem h)

end CriticalSchedule

namespace Dissimilarity
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Diagonal entries add only zero, so this is exactly zero plus all off-diagonal values. -/
def criticalValues (d : Dissimilarity X) : Finset ℚ :=
  insert 0 ((Finset.univ : Finset (X × X)).image (fun p => d.dist p.1 p.2))

theorem dist_mem_criticalValues (d : Dissimilarity X) (x y : X) :
    d.dist x y ∈ d.criticalValues := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩

theorem mem_criticalValues_iff (d : Dissimilarity X) (a : ℚ) :
    a ∈ d.criticalValues ↔ a = 0 ∨ ∃ x y, x ≠ y ∧ a = d.dist x y := by
  constructor
  · intro ha
    rcases Finset.mem_insert.mp ha with hzero | hpair
    · exact Or.inl hzero
    · rcases Finset.mem_image.mp hpair with ⟨⟨x,y⟩, _, hv⟩
      by_cases hxy : x = y
      · subst y; exact Or.inl (hv.symm.trans (d.diagonal x))
      · exact Or.inr ⟨x,y,hxy,hv.symm⟩
  · intro ha
    rcases ha with hzero | ⟨x,y,_,hv⟩
    · subst a; exact Finset.mem_insert_self _ _
    · rw [hv]; exact d.dist_mem_criticalValues x y

def criticalSchedule (d : Dissimilarity X) : CriticalSchedule where
  values := d.criticalValues
  zero_mem := Finset.mem_insert_self _ _
  nonnegative := by
    intro a ha
    rcases (d.mem_criticalValues_iff a).mp ha with hzero | ⟨x,y,_,hv⟩
    · rw [hzero]
    · rw [hv]; exact d.nonnegative x y

/-- Pointwise reconstruction at arbitrary nonnegative rational scale, including endpoints. -/
theorem critical_reconstruction (d : Dissimilarity X) (e : Scale) (x y : X) :
    (d.threshold e).r x y ↔ (d.threshold (d.criticalSchedule.floor e)).r x y := by
  constructor
  · intro h; exact d.criticalSchedule.le_floor e (d.dist_mem_criticalValues x y) h
  · intro h; exact le_trans h (d.criticalSchedule.floor_le e)

theorem threshold_eq_critical (d : Dissimilarity X) (e : Scale) :
    d.threshold e = d.threshold (d.criticalSchedule.floor e) :=
  Tolerance.ext (d.critical_reconstruction e)

theorem terminal_threshold_total (d : Dissimilarity X) (e : Scale)
    (h : d.criticalSchedule.lastValue ≤ e.val) : ∀ x y, (d.threshold e).r x y := by
  intro x y
  exact le_trans (d.criticalSchedule.le_last (d.dist_mem_criticalValues x y)) h

theorem criticalValues_empty (d : Dissimilarity (Fin 0)) : d.criticalValues = {0} := by
  ext a
  simp [criticalValues]

theorem criticalValues_subsingleton [Subsingleton X] (d : Dissimilarity X) :
    d.criticalValues = {0} := by
  ext a
  rw [d.mem_criticalValues_iff]
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    rcases h with h | ⟨x,y,hxy,_⟩
    · exact h
    · exact False.elim (hxy (Subsingleton.elim x y))
  · exact Or.inl

end Dissimilarity
end SurrogatePackaging
