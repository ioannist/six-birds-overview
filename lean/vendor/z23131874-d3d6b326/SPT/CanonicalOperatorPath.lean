import SPT.DestinationResampling
import SPT.OperatorPath

namespace SPT

open Matrix
universe u v w
variable {A : Type u} {Z : Type v} {O : Type w}

/-- Linear mixture of actual initialized operator-path products. -/
theorem operatorPathWeight_sum_initial {B : Type*} [Fintype B]
    (ρ : B → Z → ℝ) (G : O → Matrix Z Z ℝ) (word : List O)
    (v : Fin (word.length + 1) → Z) :
    (∑ b, operatorPathWeight (ρ b) G word v) =
      operatorPathWeight (fun z => ∑ b, ρ b z) G word v := by
  simp only [operatorPathWeight,Finset.sum_mul]

/-- Condition on the actual first observed state and sum every hidden first
    state INTO the tail initialization. Global readout lumpability is not used. -/
theorem operator_observation_step_initial [Fintype Z] [DecidableEq A]
    (r : Z → A) (ρ : Z → ℝ) (G : O → Matrix Z Z ℝ) (o : O) (word : List O)
    (a : A) (v : Fin (word.length + 1) → A) :
    finitePush (pathLens r (word.length + 2)) (operatorPathWeight ρ G (o :: word)) (Fin.cons a v) =
      finitePush (pathLens r (word.length + 1))
        (operatorPathWeight (fun y => ∑ z, if r z = a then ρ z * G o z y else 0) G word) v := by
  classical
  rw [pushed_operatorPath_cons]
  have hi (z : Z) :
      (if r z = a then finitePush (pathLens r (word.length + 1))
        (operatorPathWeight (fun y => ρ z * G o z y) G word) v else 0) =
      finitePush (pathLens r (word.length + 1))
        (operatorPathWeight (fun y => if r z = a then ρ z * G o z y else 0) G word) v := by
    by_cases hz : r z = a <;> simp [hz,finitePush,operatorPathWeight]
  simp_rw [hi]
  simp only [finitePush,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : pathLens r (word.length + 1) w = v
  · simp only [hw,if_true]
    exact operatorPathWeight_sum_initial _ G word w
  · simp [hw]

/-- Canonical encoding is an intertwiner in the OPPOSITE direction to global
    readout lumping. Its actual own-fiber profile makes observed conditioning
    retain a canonical law, deriving the complete boundary path law. -/
theorem canonical_operator_current_path_law [Fintype A] [Fintype Z] [DecidableEq A]
    (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, destinationEncoding r k * tgt o = src o * destinationEncoding r k)
    (ρ : A → ℝ) (word : List O) :
    finitePush (pathLens r (word.length + 1))
      (operatorPathWeight (ρ ᵥ* destinationEncoding r k) tgt word) =
        operatorPathWeight ρ src word := by
  induction word generalizing ρ with
  | nil =>
    change finitePush (pathLens r 1)
      (markovPathWeight (ρ ᵥ* destinationEncoding r k) (destinationKernel r k (0 : Matrix A A ℝ)) 0) =
        markovPathWeight ρ (0 : Matrix A A ℝ) 0
    exact destination_current_path_law r k hk ρ _ 0
  | cons o word ih =>
    funext w
    obtain ⟨⟨a,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (word.length + 2) => A)).surjective w
    change finitePush (pathLens r (word.length + 2))
      (operatorPathWeight (ρ ᵥ* destinationEncoding r k) tgt (o :: word)) (Fin.cons a v) =
        operatorPathWeight ρ src (o :: word) (Fin.cons a v)
    rw [operator_observation_step_initial]
    have hinit : (fun y => ∑ z, if r z = a then
        (ρ ᵥ* destinationEncoding r k) z * tgt o z y else 0) =
        (fun b => ρ a * src o a b) ᵥ* destinationEncoding r k := by
      rw [destination_encoded_initial]
      funext y
      have ht (z : Z) :
          (if r z = a then conditionalLift r k ρ z * tgt o z y else 0) =
            ρ a * (destinationEncoding r k a z * tgt o z y) := by
        by_cases hz : r z = a <;> simp [hz,conditionalLift,destinationEncoding,mul_assoc]
      simp only [ht,← Finset.mul_sum]
      change ρ a * (destinationEncoding r k * tgt o) a y = _
      rw [h o]
      simp only [Matrix.mul_apply,Matrix.vecMul,dotProduct,Finset.mul_sum,mul_assoc]
    rw [hinit,ih,operatorPathWeight_cons]

theorem canonical_operator_observed_path_law {B : Type*} [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq B]
    (f : A → B) (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, destinationEncoding r k * tgt o = src o * destinationEncoding r k)
    (ρ : A → ℝ) (word : List O) :
    finitePush (pathLens (f ∘ r) (word.length + 1))
      (operatorPathWeight (ρ ᵥ* destinationEncoding r k) tgt word) =
      finitePush (pathLens f (word.length + 1)) (operatorPathWeight ρ src word) := by
  have hc : pathLens (f ∘ r) (word.length + 1) =
      pathLens f (word.length + 1) ∘ pathLens r (word.length + 1) := rfl
  rw [hc,← finitePush_comp,canonical_operator_current_path_law r k hk src tgt h]

/-- Extended OBSERVED word-boundary KL equality includes infinity. This does
    not infer full hidden-word KL equality from canonical intertwining alone. -/
theorem canonical_operator_observed_path_arrow {B : Type*} [Fintype A] [Fintype Z] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (f : A → B) (r : Z → A) (k : Z → ℝ) (hk : ∀ a, finitePush r k a = 1)
    (src : O → Matrix A A ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, destinationEncoding r k * tgt o = src o * destinationEncoding r k)
    (ρ : A → ℝ) (word : List O) :
    finitePathArrow (word.length + 1)
      (finitePush (pathLens (f ∘ r) (word.length + 1))
        (operatorPathWeight (ρ ᵥ* destinationEncoding r k) tgt word)) =
      finitePathArrow (word.length + 1)
        (finitePush (pathLens f (word.length + 1)) (operatorPathWeight ρ src word)) := by
  rw [canonical_operator_observed_path_law f r k hk src tgt h]

end SPT
