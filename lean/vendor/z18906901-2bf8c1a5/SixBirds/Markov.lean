import SixBirds.ProtocolTrap

open Matrix Finset

namespace SixBirds

def stochastic {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def probability {ι : Type} [Fintype ι] (μ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

def stationary {ι : Type} [Fintype ι] (μ : ι → ℝ) (P : Matrix ι ι ℝ) : Prop :=
  ∀ j, ∑ i, μ i * P i j = μ j

theorem stationary_of_detailedBalance {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hP : stochastic P)
    (h : detailedBalance μ P) : stationary μ P := by
  intro j
  calc
    ∑ i, μ i * P i j = ∑ i, μ j * P j i := sum_congr rfl (fun i _ => h i j)
    _ = μ j := by rw [← mul_sum, hP.2 j, mul_one]

theorem probability_product {X Φ : Type} [Fintype X] [Fintype Φ]
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π) (hs : probability s) :
    probability (fun z : X × Φ => π z.1 * s z.2) := by
  constructor
  · intro z; exact mul_nonneg (hπ.1 z.1) (hs.1 z.2)
  · simp only [Fintype.sum_prod_type, ← mul_sum, hs.2, mul_one, hπ.2]

theorem stochastic_Pphase {X Φ : Type} [Fintype X] [Fintype Φ] [DecidableEq X]
    (S : Matrix Φ Φ ℝ) (hS : stochastic S) : stochastic (Pphase (X := X) S) := by
  constructor
  · intro z z'; simp only [Pphase]; split
    · exact hS.1 _ _
    · exact le_refl 0
  · intro z
    rw [Fintype.sum_prod_type, sum_comm]
    simp [Pphase, hS.2]

theorem stochastic_Pstate {X Φ : Type} [Fintype X] [Fintype Φ] [DecidableEq Φ]
    (K : Φ → Matrix X X ℝ) (hK : ∀ φ, stochastic (K φ)) :
    stochastic (Pstate (X := X) (Φ := Φ) K) := by
  constructor
  · intro z z'; simp only [Pstate]; split
    · exact (hK z.2).1 _ _
    · exact le_refl 0
  · intro z
    simp [Pstate, Fintype.sum_prod_type, (hK z.2).2]

theorem stochastic_lifted {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (hS : stochastic S) (hK : ∀ φ, stochastic (K φ)) :
    stochastic (lifted α S K) := by
  have hp := stochastic_Pphase (X := X) S hS
  have hk := stochastic_Pstate K hK
  constructor
  · intro i j
    exact add_nonneg (mul_nonneg hα (hp.1 i j))
      (mul_nonneg (sub_nonneg.mpr hα') (hk.1 i j))
  · intro i
    simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hp.2 i, hk.2 i]
    ring

theorem stationary_product_lifted {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hs : stationary s S) (hπ : ∀ φ, stationary π (K φ)) :
    stationary (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) := by
  intro z
  simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib]
  have hp : (∑ i : X × Φ, (π i.1 * s i.2) * (α * Pphase S i z)) =
      α * π z.1 * s z.2 := by
    simp only [Fintype.sum_prod_type, Pphase]
    simp_rw [mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true]
    simp_rw [show ∀ φ, (π z.1 * s φ) * (α * S φ z.2) =
      (α * π z.1) * (s φ * S φ z.2) by intros; ring]
    rw [← mul_sum, hs z.2]
  have hk : (∑ i : X × Φ, (π i.1 * s i.2) * ((1 - α) * Pstate K i z)) =
      (1 - α) * π z.1 * s z.2 := by
    simp only [Fintype.sum_prod_type, Pstate]
    simp_rw [mul_ite, mul_zero]
    simp only [sum_ite_eq, mem_univ, if_true]
    simp_rw [show ∀ x, (π x * s z.2) * ((1 - α) * K z.2 x z.1) =
      ((1 - α) * s z.2) * (π x * K z.2 x z.1) by intros; ring]
    rw [← mul_sum, hπ z.2 z.1]
    ring
  rw [hp, hk]
  ring

/-- The Markov, probability, stationarity, and reversibility conclusions together. -/
theorem protocol_trap {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hπ : probability π) (hs : probability s)
    (hS : stochastic S) (hK : ∀ φ, stochastic (K φ))
    (hSr : detailedBalance s S) (hKr : ∀ φ, detailedBalance π (K φ)) :
    stochastic (lifted α S K) ∧
    probability (fun z : X × Φ => π z.1 * s z.2) ∧
    stationary (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) ∧
    detailedBalance (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) := by
  have hP := stochastic_lifted α hα hα' S K hS hK
  have hr := detailedBalance_lifted α X Φ S K π s hSr hKr
  exact ⟨hP, probability_product π s hπ hs, stationary_of_detailedBalance _ _ hP hr, hr⟩

end SixBirds
