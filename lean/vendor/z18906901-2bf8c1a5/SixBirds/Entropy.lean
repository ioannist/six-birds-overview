import SixBirds.Markov

open Matrix Finset

namespace SixBirds

noncomputable section

/-- Reciprocal support of stationary edge fluxes. Required for finite EPR. -/
def reciprocalSupport {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : Prop :=
  ∀ i j, μ i * P i j = 0 ↔ μ j * P j i = 0

/-- The finite edge contribution, with the zero-forward-flux convention.
    This real-valued definition represents KL only on reciprocal support;
    it does not represent a one-way edge's infinite contribution. -/
def edgeEntropy (a b : ℝ) : ℝ := if a = 0 then 0 else a * Real.log (a / b)

def finiteEPR {ι : Type} [Fintype ι] (μ : ι → ℝ) (P : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, edgeEntropy (μ i * P i j) (μ j * P j i)

@[simp] lemma edgeEntropy_zero (b : ℝ) : edgeEntropy 0 b = 0 := by
  simp [edgeEntropy]

@[simp] lemma edgeEntropy_self (a : ℝ) : edgeEntropy a a = 0 := by
  by_cases ha : a = 0 <;> simp [edgeEntropy, ha]

lemma edgeEntropy_scale (c a b : ℝ) :
    edgeEntropy (c * a) (c * b) = c * edgeEntropy a b := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases ha : a = 0
  · simp [ha]
  simp only [edgeEntropy, mul_ne_zero hc ha, ha, if_false]
  rw [mul_div_mul_left a b hc]
  ring

theorem reciprocalSupport_of_detailedBalance {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (h : detailedBalance μ P) :
    reciprocalSupport μ P := by
  intro i j; rw [h i j]

theorem finiteEPR_zero_of_detailedBalance {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (h : detailedBalance μ P) :
    finiteEPR μ P = 0 := by
  unfold finiteEPR
  have hz : ∀ i j, edgeEntropy (μ i * P i j) (μ j * P j i) = 0 := by
    intro i j; rw [h i j]; exact edgeEntropy_self _
  simp [hz]

/-- The edge split includes shared self-loops, whose entropy is zero. -/
lemma lifted_edgeEntropy {X Φ : Type} [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (x y : X) (φ ψ : Φ) :
    edgeEntropy
      ((π x * s φ) * lifted α S K (x, φ) (y, ψ))
      ((π y * s ψ) * lifted α S K (y, ψ) (x, φ)) =
    (if y = x then α * π x * edgeEntropy (s φ * S φ ψ) (s ψ * S ψ φ) else 0) +
    (if ψ = φ then (1 - α) * s φ *
      edgeEntropy (π x * K φ x y) (π y * K φ y x) else 0) := by
  by_cases hx : y = x <;> by_cases hφ : ψ = φ
  · subst y; subst ψ; simp [lifted, Pphase, Pstate]
  · subst y
    have hφ' : φ ≠ ψ := Ne.symm hφ
    simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pphase, Pstate, if_true, hφ, hφ', if_false, mul_zero, add_zero]
    rw [show (π x * s φ) * (α * S φ ψ) = (α * π x) * (s φ * S φ ψ) by ring,
      show (π x * s ψ) * (α * S ψ φ) = (α * π x) * (s ψ * S ψ φ) by ring]
    exact edgeEntropy_scale _ _ _
  · subst ψ
    have hx' : x ≠ y := Ne.symm hx
    simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pphase, Pstate, if_true, hx, hx', if_false, mul_zero, zero_add]
    rw [show (π x * s φ) * ((1 - α) * K φ x y) =
        ((1 - α) * s φ) * (π x * K φ x y) by ring,
      show (π y * s φ) * ((1 - α) * K φ y x) =
        ((1 - α) * s φ) * (π y * K φ y x) by ring]
    exact edgeEntropy_scale _ _ _
  · have hx' : x ≠ y := Ne.symm hx
    have hφ' : φ ≠ ψ := Ne.symm hφ
    simp [lifted, Pphase, Pstate, hx, hx', hφ, hφ']

/-- Algebraic decomposition; probability and reciprocal-support hypotheses
    connect this finite expression to the actual KL entropy production. -/
theorem finiteEPR_lifted {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π) :
    finiteEPR (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) =
    α * finiteEPR s S + (1 - α) * ∑ φ, s φ * finiteEPR π (K φ) := by
  have hp (x : X) (φ : Φ) :
      (∑ y, ∑ ψ, if y = x then
        α * π x * edgeEntropy (s φ * S φ ψ) (s ψ * S ψ φ) else 0) =
      α * π x * ∑ ψ, edgeEntropy (s φ * S φ ψ) (s ψ * S ψ φ) := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [← mul_sum]
  simp only [finiteEPR, Fintype.sum_prod_type, lifted_edgeEntropy, sum_add_distrib]
  simp_rw [hp]
  simp only [sum_ite_eq', mem_univ, if_true]
  simp_rw [← mul_sum]
  congr 1
  · simp_rw [mul_assoc, ← mul_sum]
    rw [← sum_mul, hπ.2]
    ring
  · rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum]

/-- Reversible conditional kernels contribute no entropy. -/
theorem finiteEPR_lifted_clock_only {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ) (hπ : probability π)
    (hK : ∀ φ, detailedBalance π (K φ)) :
    finiteEPR (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) =
    α * finiteEPR s S := by
  rw [finiteEPR_lifted α S K π s hπ]
  simp [finiteEPR_zero_of_detailedBalance π _ (hK _)]

theorem reciprocalSupport_lifted {X Φ : Type} [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hS : reciprocalSupport s S) (hK : ∀ φ, reciprocalSupport π (K φ)) :
    reciprocalSupport (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) := by
  intro ⟨x, φ⟩ ⟨y, ψ⟩
  by_cases hx : y = x <;> by_cases hφ : ψ = φ
  · subst y; subst ψ; rfl
  · subst y
    have hφ' := Ne.symm hφ
    simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pphase, Pstate, if_true, hφ, hφ', if_false, mul_zero, add_zero]
    rw [show (π x * s φ) * (α * S φ ψ) = (α * π x) * (s φ * S φ ψ) by ring,
      show (π x * s ψ) * (α * S ψ φ) = (α * π x) * (s ψ * S ψ φ) by ring]
    have h := hS φ ψ
    simp only [mul_eq_zero] at h ⊢
    tauto
  · subst ψ
    have hx' := Ne.symm hx
    simp only [lifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pphase, Pstate, if_true, hx, hx', if_false, mul_zero, zero_add]
    rw [show (π x * s φ) * ((1 - α) * K φ x y) =
        ((1 - α) * s φ) * (π x * K φ x y) by ring,
      show (π y * s φ) * ((1 - α) * K φ y x) =
        ((1 - α) * s φ) * (π y * K φ y x) by ring]
    have h := hK φ x y
    simp only [mul_eq_zero] at h ⊢
    tauto
  · have hx' := Ne.symm hx
    have hφ' := Ne.symm hφ
    simp [lifted, Pphase, Pstate, hx, hx', hφ, hφ']

/-- A finite-KL clock audit with all Markov, stationarity, and support bridges
    established. The clock may be nonreversible. -/
theorem clock_audit {X Φ : Type} [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (S : Matrix Φ Φ ℝ) (K : Φ → Matrix X X ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hπ : probability π) (hs : probability s)
    (hS : stochastic S) (hK : ∀ φ, stochastic (K φ))
    (hsS : stationary s S) (hSr : reciprocalSupport s S)
    (hKr : ∀ φ, detailedBalance π (K φ)) :
    stochastic (lifted α S K) ∧
    probability (fun z : X × Φ => π z.1 * s z.2) ∧
    stationary (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) ∧
    reciprocalSupport (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) ∧
    finiteEPR (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) = α * finiteEPR s S := by
  exact ⟨stochastic_lifted α hα hα' S K hS hK, probability_product π s hπ hs,
    stationary_product_lifted α S K π s hsS
      (fun φ => stationary_of_detailedBalance π (K φ) (hK φ) (hKr φ)),
    reciprocalSupport_lifted α S K π s hSr
      (fun φ => reciprocalSupport_of_detailedBalance π (K φ) (hKr φ)),
    finiteEPR_lifted_clock_only α S K π s hπ hKr⟩

/-- Forward probability for a path starting at x and continuing along xs. -/
def forwardPathWeight {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : ι → List ι → ℝ
  | x, [] => μ x
  | x, y :: ys => μ x * P x y * transitionWeight P y ys
where
  transitionWeight (P : Matrix ι ι ℝ) : ι → List ι → ℝ
    | _, [] => 1
    | x, y :: ys => P x y * transitionWeight P y ys

/-- Endpoint law times the product of all transitions in the reverse direction. -/
def backwardPathWeight {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ) : ι → List ι → ℝ
  | x, [] => μ x
  | x, y :: ys => P y x * backwardPathWeight μ P y ys

lemma forwardPathWeight_eq {ι : Type} (μ : ι → ℝ) (P : Matrix ι ι ℝ)
    (x : ι) (xs : List ι) :
    forwardPathWeight μ P x xs = μ x * forwardPathWeight.transitionWeight P x xs := by
  cases xs <;> simp [forwardPathWeight, forwardPathWeight.transitionWeight, mul_assoc]

/-- Detailed balance gives equality of forward and reversed path weights at
    every horizon, without dividing by μ and hence including zero-mass states. -/
theorem pathWeight_reversal_of_detailedBalance {ι : Type}
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (h : detailedBalance μ P) :
    ∀ xs x, forwardPathWeight μ P x xs = backwardPathWeight μ P x xs := by
  intro xs
  induction xs with
  | nil => intro x; rfl
  | cons y ys ih =>
    intro x
    rw [forwardPathWeight, backwardPathWeight, ← ih y, forwardPathWeight_eq]
    rw [h x y]
    ring

/-- Actual finite-horizon KL edge sum over all state sequences; its value is
    the path-reversal KL when forward and reverse path supports agree. -/
def finitePathKL {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (T : ℕ) : ℝ :=
  ∑ path : Fin (T + 1) → ι,
    edgeEntropy
      (forwardPathWeight μ P (path 0) (List.ofFn (fun t : Fin T => path t.succ)))
      (backwardPathWeight μ P (path 0) (List.ofFn (fun t : Fin T => path t.succ)))

theorem finitePathKL_zero_of_detailedBalance {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (h : detailedBalance μ P) (T : ℕ) :
    finitePathKL μ P T = 0 := by
  unfold finitePathKL
  have he (path : Fin (T + 1) → ι) :=
    pathWeight_reversal_of_detailedBalance μ P h
      (List.ofFn (fun t : Fin T => path t.succ)) (path 0)
  simp_rw [he, edgeEntropy_self]
  simp

/-- The full null audit, including all horizons and zero-mass states. -/
theorem protocol_trap_entropy {X Φ : Type} [Fintype X] [Fintype Φ]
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
    reciprocalSupport (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) ∧
    finiteEPR (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) = 0 ∧
    ∀ T, finitePathKL (fun z : X × Φ => π z.1 * s z.2) (lifted α S K) T = 0 := by
  obtain ⟨hP, hμ, hstat, hr⟩ := protocol_trap α hα hα' S K π s hπ hs hS hK hSr hKr
  exact ⟨hP, hμ, hstat, reciprocalSupport_of_detailedBalance _ _ hr,
    finiteEPR_zero_of_detailedBalance _ _ hr,
    finitePathKL_zero_of_detailedBalance _ _ hr⟩

end
end SixBirds
