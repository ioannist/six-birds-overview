import SurrogatePackaging.PositiveMask
import SurrogatePackaging.Propagation

namespace SurrogatePackaging.Phase3Controls
noncomputable section
open scoped ComplexOrder
open MatrixSupport
open scoped Matrix BigOperators

/-- One two-vertex full block is noncommutative despite its one-point quotient. -/
theorem two_point_commutator :
    unit (0 : Fin 2) 1 * unit 1 0 - unit 1 0 * unit 0 1 =
      Matrix.diagonal ![(1 : ℂ),-1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [unit,Matrix.mul_apply,Fin.sum_univ_succ]

theorem constant_map_not_unital :
    push (fun _ : Fin 2 => (0 : Fin 1)) 1 ≠ 1 := by
  intro h
  have hh := congrArg (fun A : Mat (Fin 1) => A 0 0) h
  norm_num [push_entry,Fin.sum_univ_succ,Matrix.one_apply] at hh

theorem constant_map_not_multiplicative :
    ¬∀ A B : Mat (Fin 2),
      push (fun _ : Fin 2 => (0 : Fin 1)) (A * B) =
      push (fun _ : Fin 2 => (0 : Fin 1)) A * push (fun _ : Fin 2 => (0 : Fin 1)) B := by
  rw [multiplicative_iff_injective]
  intro h
  have hh := h (a₁ := (0 : Fin 2)) (a₂ := 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) hh

def pathTolerance3 : Tolerance (Fin 3) where
  r i j := i = j ∨ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  refl i := Or.inl rfl
  symm h := by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem path_tolerance_not_transitive : ¬Transitive pathTolerance3.r := by
  intro h
  have hh := h (x := (0 : Fin 3)) (y := 1) (z := 2)
    (by norm_num [pathTolerance3]) (by norm_num [pathTolerance3])
  norm_num [pathTolerance3] at hh
  omega

theorem path_mask_idempotent_but_not_positive :
    (∀ A, mask pathTolerance3 (mask pathTolerance3 A) = mask pathTolerance3 A) ∧
    ¬Positive (maskLinear pathTolerance3) :=
  ⟨mask_idempotent _,fun h => path_tolerance_not_transitive
    ((mask_positive_iff_transitive _).mp h)⟩

end
end SurrogatePackaging.Phase3Controls
