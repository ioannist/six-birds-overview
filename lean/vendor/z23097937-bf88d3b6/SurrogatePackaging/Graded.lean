import SurrogatePackaging.Basic
import QuotientAtlas.Tolerance.Basic
import Mathlib

/-! SPT-T0 input layer. The tolerance type is P3's, not a second incompatible relation.
No triangle or point separation is inserted into Dissimilarity. -/
namespace SurrogatePackaging

abbrev Tolerance (X : Type) := QuotientAtlas.Tolerance.ToleranceRel X

namespace Tolerance
@[ext] theorem ext {X : Type} {T S : Tolerance X}
    (h : ∀ x y, T.r x y ↔ S.r x y) : T = S := by
  have hr : T.r = S.r := funext (fun x => funext (fun y => propext (h x y)))
  cases T
  cases S
  cases hr
  rfl
end Tolerance

namespace Scale

def zero : Scale := ⟨0, le_rfl⟩
def add (e t : Scale) : Scale := ⟨e.val + t.val, add_nonneg e.property t.property⟩
@[simp] theorem add_val (e t : Scale) : (add e t).val = e.val + t.val := rfl
@[simp] theorem zero_add (e : Scale) : add zero e = e := by
  apply Subtype.ext
  exact _root_.zero_add e.val
@[simp] theorem add_zero (e : Scale) : add e zero = e := by
  apply Subtype.ext
  exact _root_.add_zero e.val
theorem add_assoc (a b c : Scale) : add (add a b) c = add a (add b c) := by
  apply Subtype.ext
  exact _root_.add_assoc a.val b.val c.val
theorem add_mono_right {a b : Scale} (h : a.val ≤ b.val) (c : Scale) :
    (add a c).val ≤ (add b c).val := by
  change a.val + c.val ≤ b.val + c.val
  simpa [add_comm] using add_le_add_right h c.val
end Scale

structure Dissimilarity (X : Type) where
  dist : X → X → ℚ
  nonnegative : ∀ x y, 0 ≤ dist x y
  symmetric : ∀ x y, dist x y = dist y x
  diagonal : ∀ x, dist x x = 0

namespace Dissimilarity
@[ext] theorem ext {X : Type} {d e : Dissimilarity X}
    (h : ∀ x y, d.dist x y = e.dist x y) : d = e := by
  have hd := funext (fun x => funext (h x))
  cases d
  cases e
  cases hd
  rfl

def threshold {X : Type} (d : Dissimilarity X) (e : Scale) : Tolerance X where
  r x y := d.dist x y ≤ e.val
  refl x := by rw [d.diagonal]; exact e.property
  symm := by intro x y h; rwa [d.symmetric y x]

@[simp] theorem threshold_iff {X : Type} (d : Dissimilarity X) (e : Scale) (x y : X) :
    (d.threshold e).r x y ↔ d.dist x y ≤ e.val := Iff.rfl

theorem threshold_nested {X : Type} (d : Dissimilarity X) {e t : Scale}
    (h : e.val ≤ t.val) : ∀ x y, (d.threshold e).r x y → (d.threshold t).r x y := by
  intro x y hxy
  exact le_trans hxy h

/-- The zero tolerance can fail transitivity; no setoid is created here. -/
@[simp] theorem zero_threshold_iff {X : Type} (d : Dissimilarity X) (x y : X) :
    (d.threshold Scale.zero).r x y ↔ d.dist x y = 0 := by
  constructor
  · intro h; exact le_antisymm h (d.nonnegative x y)
  · intro h; change d.dist x y ≤ 0; rw [h]
end Dissimilarity

structure FiniteTolerance where
  size : ℕ
  tolerance : Tolerance (Fin size)
structure FiniteDissimilarity where
  size : ℕ
  dissimilarity : Dissimilarity (Fin size)
/-- A separate object wrapper keeps budgeted arrows separate from strict arrows. -/
structure ShiftedDissimilarity where
  size : ℕ
  dissimilarity : Dissimilarity (Fin size)

end SurrogatePackaging
