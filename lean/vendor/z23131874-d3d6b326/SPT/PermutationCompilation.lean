import SPT.Descent
import SPT.FiniteKernel
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

namespace SPT

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

instance fixedPointDecidableEq [DecidableEq α] (e : α → α) : DecidableEq (Fix e) :=
  inferInstanceAs (DecidableEq {x : α // e x = x})

instance fixedPointFintype [Fintype α] [DecidableEq α] (e : α → α) : Fintype (Fix e) :=
  inferInstanceAs (Fintype {x : α // e x = x})

/-- Composition of deterministic maps matches row-matrix multiplication. -/
theorem lensMatrix_comp [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) :
    lensMatrix f * lensMatrix g = lensMatrix (g ∘ f) := by
  ext a c
  simp only [Matrix.mul_apply, lensMatrix]
  simp only [ite_mul, one_mul, zero_mul]
  simp

theorem permutation_matrix_pow [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (τ : ℕ) :
    (lensMatrix c) ^ τ = lensMatrix (c ^ τ) := by
  induction τ with
  | zero =>
    ext i j
    simp [lensMatrix, Matrix.one_apply]
  | succ τ ih =>
    calc
      (lensMatrix c) ^ (τ + 1) = (lensMatrix c) ^ τ * lensMatrix c := pow_succ _ _
      _ = lensMatrix (c ^ τ) * lensMatrix c := by rw [ih]
      _ = lensMatrix (c ∘ (c ^ τ)) := lensMatrix_comp _ _
      _ = lensMatrix (c ^ (τ + 1)) := by
        congr 1
        funext x
        rw [pow_succ']
        rfl

/-- The finite permutation order supplies a positive return time. The kernel
    itself is unchanged; this is a construction, not a return-time hypothesis. -/
theorem finite_permutation_return_time [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) :
    ∃ τ : ℕ, 0 < τ ∧ (lensMatrix c) ^ τ = (1 : Matrix α α ℝ) := by
  refine ⟨orderOf c, orderOf_pos c, ?_⟩
  rw [permutation_matrix_pow, pow_orderOf_eq_one]
  ext i j
  simp [lensMatrix, Matrix.one_apply]

/-- Every exact deterministic package is realized after the derived positive
    return time of a finite bijective dynamics. The lens reads the package's
    fixed point and the prototype is that point, so fiber support is exact. -/
theorem finite_permutation_package_compilation [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) {e : α → α} (he : Idempotent e) :
    ∃ τ : ℕ, 0 < τ ∧
      (lensMatrix c) ^ τ * lensMatrix (r he) * lensMatrix (i (e := e)) = lensMatrix e := by
  classical
  obtain ⟨τ, hτ, hreturn⟩ := finite_permutation_return_time c
  refine ⟨τ, hτ, ?_⟩
  rw [hreturn, Matrix.one_mul, lensMatrix_comp]
  rfl

/-- The prototypes used by the compiler lie on the actual new lens fibers. -/
theorem fixed_point_prototype_support {e : α → α} (he : Idempotent e)
    (q : Fix e) : r he (i q) = q := by
  apply Subtype.ext
  exact q.property

end SPT
