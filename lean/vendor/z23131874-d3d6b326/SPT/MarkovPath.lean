import SPT.PathAudit
import SPT.Protocol
import SPT.Reencoding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace SPT

universe u
variable {Z : Type u}

/-- The actual Markov path weight for horizon T: T+1 state observations. -/
def markovPathWeight (ρ : Z → ℝ) (P : Z → Z → ℝ) (T : ℕ)
    (w : Fin (T + 1) → Z) : ℝ :=
  ρ (w 0) * ∏ i : Fin T, P (w i.castSucc) (w i.succ)

theorem markovPathWeight_nonneg (ρ : Z → ℝ) (P : Z → Z → ℝ) (T : ℕ)
    (hρ : ∀ z, 0 ≤ ρ z) (hP : ∀ i j, 0 ≤ P i j) (w : Fin (T + 1) → Z) :
    0 ≤ markovPathWeight ρ P T w :=
  mul_nonneg (hρ _) (Finset.prod_nonneg (fun _ _ => hP _ _))

theorem markovPathWeight_cons (ρ : Z → ℝ) (P : Z → Z → ℝ) (T : ℕ)
    (x : Z) (w : Fin (T + 1) → Z) :
    markovPathWeight ρ P (T + 1) (Fin.cons x w) =
      markovPathWeight (fun y => ρ x * P x y) P T w := by
  simp only [markovPathWeight, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_succ]
  ring

/-- Normalization is derived from stochastic rows, not a supplied path-law field.
    The stronger equality holds for arbitrary real initial weights. -/
theorem markovPathWeight_total [Fintype Z] (ρ : Z → ℝ) (P : Matrix Z Z ℝ)
    (hP : Stochastic P) (T : ℕ) :
    (∑ w, markovPathWeight ρ P T w) = ∑ z, ρ z := by
  induction T generalizing ρ with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Z)).sum_comp
      (markovPathWeight ρ P 0), Fintype.sum_prod_type]
    simp [Fin.consEquiv, markovPathWeight]
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T + 2) => Z)).sum_comp
      (markovPathWeight ρ P (T + 1)), Fintype.sum_prod_type]
    change (∑ x, ∑ w, markovPathWeight ρ P (T + 1) (Fin.cons x w)) = ∑ z, ρ z
    simp_rw [markovPathWeight_cons, ih]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, hP.2 x, mul_one]

/-- Full path-space DPI for the declared Markov law and the actual lens image. -/
theorem markovPathArrow_data_processing [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq X]
    (f : Z → X) (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (T : ℕ)
    (hρ : ∀ z, 0 ≤ ρ z) (hP : Stochastic P) :
    finitePathArrow (T + 1) (finitePush (pathLens f (T + 1)) (markovPathWeight ρ P T)) ≤
      finitePathArrow (T + 1) (markovPathWeight ρ P T) :=
  finitePathArrow_data_processing _ _ _ (markovPathWeight_nonneg ρ P T hρ hP.1)

/-- Detailed balance telescopes WITHOUT dividing by initial or transition mass.
    Consequently zero-weight components and absent edges cause no proof gap. -/
theorem detailedBalance_path_products (ρ : Z → ℝ) (P : Z → Z → ℝ)
    (hDB : DetailedBalance ρ P) (T : ℕ) (w : Fin (T + 1) → Z) :
    ρ (w 0) * (∏ i : Fin T, P (w i.castSucc) (w i.succ)) =
      ρ (w (Fin.last T)) * (∏ i : Fin T, P (w i.succ) (w i.castSucc)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    let tail : Fin (T + 1) → Z := fun i => w i.succ
    have ht := ih tail
    simp only [tail, Fin.succ_castSucc, Fin.succ_last] at ht
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero]
    calc
      ρ (w 0) * (P (w 0) (w (Fin.succ 0)) *
          ∏ i : Fin T, P (w i.succ.castSucc) (w i.succ.succ)) =
        P (w (Fin.succ 0)) (w 0) * (ρ (w (Fin.succ 0)) *
          ∏ i : Fin T, P (w i.succ.castSucc) (w i.succ.succ)) := by
            rw [← mul_assoc, hDB (w 0) (w (Fin.succ 0))]
            ring
      _ = P (w (Fin.succ 0)) (w 0) * (ρ (w (Fin.last (T + 1))) *
          ∏ i : Fin T, P (w i.succ.succ) (w i.succ.castSucc)) := by rw [ht]
      _ = _ := by ring

/-- Reversing the actual finite path reverses every edge and swaps the endpoints. -/
theorem markovPathWeight_reverse (ρ : Z → ℝ) (P : Z → Z → ℝ)
    (T : ℕ) (w : Fin (T + 1) → Z) :
    markovPathWeight ρ P T (pathReverse (T + 1) w) =
      ρ (w (Fin.last T)) * ∏ i : Fin T, P (w i.succ) (w i.castSucc) := by
  simp only [markovPathWeight, pathReverse, Fin.rev_zero, Fin.rev_castSucc, Fin.rev_succ]
  congr 1
  simpa using Equiv.prod_comp (Fin.revPerm (n := T)) (fun i => P (w i.succ) (w i.castSucc))

theorem detailedBalance_path_reversal (ρ : Z → ℝ) (P : Z → Z → ℝ)
    (hDB : DetailedBalance ρ P) (T : ℕ) (w : Fin (T + 1) → Z) :
    markovPathWeight ρ P T w = markovPathWeight ρ P T (pathReverse (T + 1) w) := by
  rw [markovPathWeight_reverse]
  exact detailedBalance_path_products ρ P hDB T w

/-- Detailed balance at the actual initial law forces zero arrow at every horizon. -/
theorem detailedBalance_pathArrow_zero [Fintype Z]
    (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hP : Stochastic P) (hDB : DetailedBalance ρ P) (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight ρ P T) = 0 := by
  apply (finitePathArrow_eq_zero_iff _ _ (markovPathWeight_nonneg ρ P T hρ hP.1)).mpr
  exact detailedBalance_path_reversal ρ P hDB T

/-- At one step, zero path arrow is EXACTLY detailed balance at the initial law.
    No stationary or irreducibility premise is inserted. -/
theorem one_step_pathArrow_zero_iff [Fintype Z]
    (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hP : Stochastic P) :
    finitePathArrow 2 (markovPathWeight ρ P 1) = 0 ↔ DetailedBalance ρ P := by
  constructor
  · intro hz
    have h := (finitePathArrow_eq_zero_iff 2 _
      (markovPathWeight_nonneg ρ P 1 hρ hP.1)).mp hz
    intro i j
    simpa [markovPathWeight, pathReverse] using h ![i, j]
  · intro hDB
    exact detailedBalance_pathArrow_zero ρ P hρ hP hDB 1

/-- If the initial law is a probability law, the path and true macro law are
    normalized at every horizon, including unused macro labels. -/
theorem markov_macro_path_total [Fintype Z] {X : Type*} [Fintype X] [DecidableEq X]
    (f : Z → X) (ρ : Z → ℝ) (P : Matrix Z Z ℝ)
    (hP : Stochastic P) (hρtotal : (∑ z, ρ z) = 1) (T : ℕ) :
    (∑ w, finitePush (pathLens f (T + 1)) (markovPathWeight ρ P T) w) = 1 := by
  rw [finitePush_total, markovPathWeight_total ρ P hP, hρtotal]

/-- Transport the actual kernel and initial law, then return the original
    Markov path weight pointwise. No replacement audit law is introduced. -/
theorem markovPathWeight_transport {X : Type*} (c : Z ≃ X)
    (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (T : ℕ) (w : Fin (T + 1) → X) :
    markovPathWeight (ρ ∘ c.symm) (transportMatrix c c P) T w =
      markovPathWeight ρ P T (pathLens c.symm (T + 1) w) := rfl

/-- The transported Markov path law is precisely the true bijective pushforward. -/
theorem markovPathWeight_push_transport [Fintype Z]
    {X : Type*} [DecidableEq X] (c : Z ≃ X)
    (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (T : ℕ) :
    finitePush (pathLens c (T + 1)) (markovPathWeight ρ P T) =
      markovPathWeight (ρ ∘ c.symm) (transportMatrix c c P) T := by
  funext w
  exact (finitePush_equiv (pathEquiv c (T + 1)) (markovPathWeight ρ P T) w).trans rfl

/-- The original declared path audit is invariant under the actual finite-state
    kernel/initial-law reencoding, including infinite KL. -/
theorem markovPathArrow_transport [Fintype Z]
    {X : Type*} [Fintype X] [DecidableEq X] (c : Z ≃ X)
    (ρ : Z → ℝ) (P : Matrix Z Z ℝ) (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight (ρ ∘ c.symm) (transportMatrix c c P) T) =
      finitePathArrow (T + 1) (markovPathWeight ρ P T) := by
  rw [← markovPathWeight_push_transport c ρ P T]
  exact finitePathArrow_reencoding c (T + 1) _

end SPT
