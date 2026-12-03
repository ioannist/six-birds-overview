import Mathlib

open Matrix

namespace SixBirds

def detailedBalance {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : Prop :=
  ∀ i j, μ i * P i j = μ j * P j i

def Pphase {X Φ : Type} [DecidableEq X] (S : Matrix Φ Φ ℝ) : Matrix (X × Φ) (X × Φ) ℝ
  | (x, φ), (x', φ') => if x' = x then S φ φ' else 0

def Pstate {X Φ : Type} [DecidableEq Φ] (K : Φ → Matrix X X ℝ) : Matrix (X × Φ) (X × Φ) ℝ
  | (x, φ), (x', φ') => if φ' = φ then K φ x x' else 0

def lifted {X Φ : Type} [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ) :
    Matrix (X × Φ) (X × Φ) ℝ :=
  α • Pphase (X := X) S + (1 - α) • Pstate (X := X) (Φ := Φ) K

lemma detailedBalance_smul {ι : Type} (μ : ι → ℝ) (a : ℝ) (P : Matrix ι ι ℝ)
    (hP : detailedBalance μ P) :
    detailedBalance μ (a • P) := by
  intro i j
  calc
    μ i * ((a • P) i j) = a * (μ i * P i j) := by
      simp [Matrix.smul_apply, mul_left_comm]
    _ = a * (μ j * P j i) := by rw [hP i j]
    _ = μ j * ((a • P) j i) := by
      simp [Matrix.smul_apply, mul_left_comm]

lemma detailedBalance_add {ι : Type} (μ : ι → ℝ) (P Q : Matrix ι ι ℝ)
    (hP : detailedBalance μ P) (hQ : detailedBalance μ Q) :
    detailedBalance μ (P + Q) := by
  intro i j
  calc
    μ i * ((P + Q) i j) = μ i * P i j + μ i * Q i j := by simp [mul_add]
    _ = μ j * P j i + μ j * Q j i := by rw [hP i j, hQ i j]
    _ = μ j * ((P + Q) j i) := by simp [mul_add]

lemma detailedBalance_Pphase {X Φ : Type} [DecidableEq X]
    (S : Matrix Φ Φ ℝ) (π : X → ℝ) (s : Φ → ℝ)
    (hS : detailedBalance s S) :
    detailedBalance (fun z : X × Φ => π z.1 * s z.2) (Pphase (X := X) S) := by
  intro z z'
  rcases z with ⟨x, φ⟩
  rcases z' with ⟨x', φ'⟩
  by_cases hxx : x = x'
  · subst hxx
    have hs' := congrArg (fun t => π x * t) (hS φ φ')
    simpa [Pphase, mul_assoc, mul_left_comm, mul_comm] using hs'
  · have hxx' : x' ≠ x := by intro hx; exact hxx hx.symm
    simp [Pphase, hxx, hxx']

lemma detailedBalance_Pstate {X Φ : Type} [DecidableEq Φ]
    (K : Φ → Matrix X X ℝ) (π : X → ℝ) (s : Φ → ℝ)
    (hK : ∀ φ, detailedBalance π (K φ)) :
    detailedBalance (fun z : X × Φ => π z.1 * s z.2) (Pstate (X := X) (Φ := Φ) K) := by
  intro z z'
  rcases z with ⟨x, φ⟩
  rcases z' with ⟨x', φ'⟩
  by_cases hφ : φ = φ'
  · subst hφ
    have hk' := congrArg (fun t => s φ * t) (hK φ x x')
    simpa [Pstate, mul_assoc, mul_left_comm, mul_comm] using hk'
  · have hφ' : φ' ≠ φ := by intro h; exact hφ h.symm
    simp [Pstate, hφ, hφ']

theorem detailedBalance_lifted
    (α : ℝ) (X Φ : Type) [DecidableEq X] [DecidableEq Φ]
    (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hS : detailedBalance s S)
    (hK : ∀ φ, detailedBalance π (K φ)) :
    detailedBalance (fun z : X × Φ => π z.1 * s z.2) (lifted (X := X) (Φ := Φ) α S K) := by
  have hPhase :
      detailedBalance (fun z : X × Φ => π z.1 * s z.2) (Pphase (X := X) S) :=
    detailedBalance_Pphase (S := S) (π := π) (s := s) hS
  have hState :
      detailedBalance (fun z : X × Φ => π z.1 * s z.2) (Pstate (X := X) (Φ := Φ) K) :=
    detailedBalance_Pstate (K := K) (π := π) (s := s) hK
  have hPhaseSmul :
      detailedBalance (fun z : X × Φ => π z.1 * s z.2) (α • Pphase (X := X) S) :=
    detailedBalance_smul (μ := fun z : X × Φ => π z.1 * s z.2) (a := α) (P := Pphase (X := X) S) hPhase
  have hStateSmul :
      detailedBalance (fun z : X × Φ => π z.1 * s z.2) ((1 - α) • Pstate (X := X) (Φ := Φ) K) :=
    detailedBalance_smul
      (μ := fun z : X × Φ => π z.1 * s z.2)
      (a := (1 - α))
      (P := Pstate (X := X) (Φ := Φ) K) hState
  have hAdd :
      detailedBalance
        (fun z : X × Φ => π z.1 * s z.2)
        (α • Pphase (X := X) S + (1 - α) • Pstate (X := X) (Φ := Φ) K) :=
    detailedBalance_add
      (μ := fun z : X × Φ => π z.1 * s z.2)
      (P := α • Pphase (X := X) S)
      (Q := (1 - α) • Pstate (X := X) (Φ := Φ) K)
      hPhaseSmul hStateSmul
  simpa [lifted] using hAdd

end SixBirds

