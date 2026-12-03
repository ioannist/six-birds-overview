import SurrogatePackaging.Components
import Mathlib

/-! SPT-T4. Concrete complex matrix spaces, not a C*-envelope construction.
The supported-space definition is proved equivalent to its matrix-unit span.
All finite, including the empty carrier; a zero algebra is not a nontrivial
unital operator system. -/
namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]
abbrev Mat (X : Type) := Matrix X X ℂ

/-- Distinguished matrix unit; the vertex labels are retained. -/
def unit (x y : X) : Mat X := Matrix.single x y 1
@[simp] theorem unit_self (x y : X) : unit x y x y = 1 := by simp [unit]
@[simp] theorem unit_apply (x y i j : X) :
    unit x y i j = if i = x ∧ j = y then 1 else 0 := by
  simp [unit, Matrix.single, eq_comm]

def support (r : BinaryRelation X) : Submodule ℂ (Mat X) where
  carrier := {A | ∀ i j, ¬r i j → A i j = 0}
  zero_mem' := by intro i j h; rfl
  add_mem' := by intro A B hA hB i j h; simp [hA i j h, hB i j h]
  smul_mem' := by intro a A hA i j h; simp [hA i j h]

@[simp] theorem mem_support (r : BinaryRelation X) (A : Mat X) :
    A ∈ support r ↔ ∀ i j, ¬r i j → A i j = 0 := Iff.rfl

theorem unit_mem {r : BinaryRelation X} {x y : X} (h : r x y) : unit x y ∈ support r := by
  intro i j hn
  by_cases hi : i = x
  · subst i; by_cases hj : j = y
    · subst j; exact (hn h).elim
    · simp [unit, Ne.symm hj]
  · simp [unit, Ne.symm hi]

@[simp] theorem unit_mem_iff (r : BinaryRelation X) (x y : X) :
    unit x y ∈ support r ↔ r x y := by
  constructor
  · intro h; by_contra hn; have hh := h x y hn; simpa [unit] using hh
  · exact unit_mem

theorem support_mono {r s : BinaryRelation X} (h : ∀ x y, r x y → s x y) :
    support r ≤ support s := by
  intro A hA x y hs; exact hA x y (fun hr => hs (h x y hr))

theorem support_le_iff (r s : BinaryRelation X) :
    support r ≤ support s ↔ ∀ x y, r x y → s x y := by
  refine ⟨?_, support_mono⟩
  intro h x y hxy
  exact (unit_mem_iff s x y).mp (h (unit_mem hxy))

theorem support_injective : Function.Injective (support (X := X)) := by
  intro r s h; funext x y; apply propext
  constructor
  · exact (support_le_iff r s).mp (by rw [h]) x y
  · exact (support_le_iff s r).mp (by rw [h]) x y

theorem matrix_expansion (A : Mat X) : (∑ i : X, ∑ j : X, A i j • unit i j) = A := by
  simpa [unit] using Matrix.sum_sum_single A

def units (r : BinaryRelation X) : Set (Mat X) :=
  {A | ∃ x y, r x y ∧ A = unit x y}

theorem support_eq_span (r : BinaryRelation X) : support r = Submodule.span ℂ (units r) := by
  apply le_antisymm
  · intro A hA
    rw [← matrix_expansion A]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    by_cases h : r i j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,j,h,rfl⟩)
    · simpa [hA i j h] using (Submodule.zero_mem (Submodule.span ℂ (units r)))
  · apply Submodule.span_le.mpr
    rintro A ⟨i,j,h,rfl⟩; exact unit_mem h

/-- Coordinates indexed only by allowed ordered pairs. -/
def coordinateEquiv (r : BinaryRelation X) :
    support r ≃ₗ[ℂ] ({p : X × X // r p.1 p.2} → ℂ) where
  toFun A p := A.val p.val.1 p.val.2
  invFun u := ⟨fun i j => if h : r i j then u ⟨(i,j),h⟩ else 0,
    by intro i j h; simp [h]⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    by_cases h : r i j
    · simp [h]
    · simp [h, A.property i j h]
  right_inv u := by funext p; simp [p.property]
  map_add' A B := rfl
  map_smul' a A := rfl

theorem dimension (r : BinaryRelation X) :
    Module.finrank ℂ (support r) = Fintype.card {p : X × X // r p.1 p.2} := by
  classical
  rw [(coordinateEquiv r).finrank_eq]
  simp

theorem one_mem (T : Tolerance X) : (1 : Mat X) ∈ support T.r := by
  intro i j h
  have hij : i ≠ j := by intro he; subst j; exact h (T.refl i)
  simp [Matrix.one_apply, hij]

theorem adjoint_mem (T : Tolerance X) {A : Mat X} (hA : A ∈ support T.r) :
    A.conjTranspose ∈ support T.r := by
  intro i j h
  simp [Matrix.conjTranspose_apply, hA j i (fun hh => h (T.symm hh))]

@[simp] theorem unit_mul (a b c d : X) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  classical
  by_cases h : b = c
  · subst c
    simp [unit]
  · rw [if_neg h]
    ext i j
    simp only [Matrix.mul_apply, unit_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hxb : x = b
    · subst x
      simp [unit, h]
    · simp [unit, hxb]

theorem mul_apply_unit_right (A : Mat X) (x y i j : X) :
    (A * unit x y) i j = if j = y then A i x else 0 := by
  by_cases h : j = y
  · subst j
    simpa [unit] using Matrix.mul_single_apply_same (1 : ℂ) x y i A
  · simpa [h, unit] using Matrix.mul_single_apply_of_ne (1 : ℂ) x y i j h A

theorem mul_apply_unit_left (A : Mat X) (x y i j : X) :
    (unit x y * A) i j = if i = x then A y j else 0 := by
  by_cases h : i = x
  · subst i
    simpa [unit] using Matrix.single_mul_apply_same (1 : ℂ) x y j A
  · simpa [h, unit] using Matrix.single_mul_apply_of_ne (1 : ℂ) x y i j h A

/-- Span of all products; not the nonlinear set of individual products. -/
def productSpan (U V : Submodule ℂ (Mat X)) : Submodule ℂ (Mat X) :=
  Submodule.span ℂ {M | ∃ A ∈ U, ∃ B ∈ V, M = A * B}

theorem mul_mem_productSpan {U V : Submodule ℂ (Mat X)}
    {A B : Mat X} (hA : A ∈ U) (hB : B ∈ V) : A * B ∈ productSpan U V :=
  Submodule.subset_span ⟨A,hA,B,hB,rfl⟩

theorem mul_supported {r s : BinaryRelation X} {A B : Mat X}
    (hA : A ∈ support r) (hB : B ∈ support s) :
    A * B ∈ support (relationComp r s) := by
  intro i k h
  change (∑ j, A i j * B j k) = 0
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hr : r i j
  · rw [hB j k (fun hs => h ⟨j,hr,hs⟩), mul_zero]
  · rw [hA i j hr, zero_mul]

theorem product_support (r s : BinaryRelation X) :
    productSpan (support r) (support s) = support (relationComp r s) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨A,hA,B,hB,rfl⟩; exact mul_supported hA hB
  · rw [support_eq_span]
    apply Submodule.span_le.mpr
    rintro M ⟨x,z,⟨y,hxy,hyz⟩,rfl⟩
    have hh := mul_mem_productSpan (unit_mem hxy) (unit_mem hyz)
    simpa using hh

def MultiplicationClosed (r : BinaryRelation X) : Prop :=
  ∀ A ∈ support r, ∀ B ∈ support r, A * B ∈ support r

theorem multiplicationClosed_iff_transitive (r : BinaryRelation X) :
    MultiplicationClosed r ↔ Transitive r := by
  constructor
  · intro h x y z hxy hyz
    have hh := h (unit x y) (unit_mem hxy) (unit y z) (unit_mem hyz)
    rw [unit_mul, if_pos rfl] at hh
    exact (unit_mem_iff r x z).mp hh
  · intro h A hA B hB
    exact support_mono (fun x z ⟨y,hxy,hyz⟩ => h hxy hyz) (mul_supported hA hB)

end
end SurrogatePackaging.MatrixSupport
