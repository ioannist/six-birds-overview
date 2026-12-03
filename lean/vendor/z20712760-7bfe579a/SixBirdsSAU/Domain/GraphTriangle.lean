import SixBirdsSAU.Domain.GraphCohomology
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace SixBirdsSAU.Domain.GraphCohomology

variable {k : Type u} [Field k]

def triangle : Graph (Fin 3) (Fin 3) where
  source := id
  target := ![1, 2, 0]

def trianglePeriod : Cochain (Fin 3) k →ₗ[k] k where
  toFun a := a 0 + a 1 + a 2
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' r a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem triangle_exact_iff (a : Cochain (Fin 3) k) :
    (∃ φ, coboundary triangle φ = a) ↔ trianglePeriod a = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    change (φ 1 - φ 0) + (φ 2 - φ 1) + (φ 0 - φ 2) = 0
    ring
  · intro periodZero
    refine ⟨![0, a 0, a 0 + a 1], ?_⟩
    ext e
    fin_cases e
    · simp [coboundary, triangle]
    · simp [coboundary, triangle]
    · change 0 - (a 0 + a 1) = a 2
      change a 0 + a 1 + a 2 = 0 at periodZero
      linear_combination -periodZero

theorem triangle_range_eq_kernel :
    LinearMap.range (coboundary (k := k) triangle) = LinearMap.ker trianglePeriod := by
  ext a
  exact triangle_exact_iff a

theorem trianglePeriod_surjective : Function.Surjective (trianglePeriod (k := k)) := by
  intro r
  exact ⟨![r, 0, 0], by simp [trianglePeriod]⟩

noncomputable def triangleObstructionEquiv : Obstruction triangle k ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ triangle_range_eq_kernel).trans
    (trianglePeriod.quotKerEquivOfSurjective trianglePeriod_surjective)

def triangleWitness : Cochain (Fin 3) k := ![1, 0, 0]

theorem triangle_witness : ¬ ∃ φ, coboundary (k := k) triangle φ = triangleWitness := by
  intro exactWitness
  have zero := (triangle_exact_iff triangleWitness).mp exactWitness
  simp [triangleWitness, trianglePeriod] at zero

theorem triangle_h1 : Module.finrank k (Obstruction triangle k) = 1 ∧
    classOf (k := k) triangle (triangleWitness (k := k)) ≠ 0 := by
  constructor
  · exact triangleObstructionEquiv.finrank_eq.trans (Module.finrank_self k)
  · intro zero
    exact triangle_witness ((class_zero_iff_exact triangle triangleWitness).mp zero)

end SixBirdsSAU.Domain.GraphCohomology
