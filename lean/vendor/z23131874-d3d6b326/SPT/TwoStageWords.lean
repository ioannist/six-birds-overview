import SPT.TwoStageCompilation

namespace SPT

universe u v
variable {A : Type u} {I : Type v}

/-- No family finiteness premise: none is identity source free evolution; some
    j is any admitted stochastic source matrix, exact idempotent when packaged. -/
def twoStageSourceGenerator [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) : Option I → Matrix A A ℝ
  | none => 1
  | some j => packages j

noncomputable def twoStageTargetGenerator [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) : Option I → Matrix (A × A) (A × A) ℝ
  | none => 1
  | some j => twoStagePackage (packages j)

theorem twoStageSourceGenerator_stochastic [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j)) :
    ∀ o, Stochastic (twoStageSourceGenerator packages o) := by
  intro o
  cases o with
  | none => exact stochastic_one
  | some j => exact hE j

theorem twoStageTargetGenerator_stochastic [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j)) :
    ∀ o, Stochastic (twoStageTargetGenerator packages o) := by
  intro o
  cases o with
  | none => exact stochastic_one
  | some j => exact twoStagePackage_stochastic _ (hE j)

theorem twoStageGenerator_readout [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (o : Option I) :
    twoStageTargetGenerator packages o * lensMatrix memoryReadout =
      lensMatrix memoryReadout * twoStageSourceGenerator packages o := by
  cases o with
  | none => simp [twoStageTargetGenerator,twoStageSourceGenerator]
  | some j => exact twoStagePackage_readout (packages j)

theorem twoStageGenerator_encode [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (o : Option I) :
    lensMatrix (memoryEncode (A := A)) * twoStageTargetGenerator packages o =
      twoStageSourceGenerator packages o * lensMatrix memoryEncode := by
  cases o with
  | none => simp [twoStageTargetGenerator,twoStageSourceGenerator]
  | some j => exact twoStagePackage_encode (packages j)

theorem twoStage_words_readout [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    (word.map (twoStageTargetGenerator packages)).prod * lensMatrix memoryReadout =
      lensMatrix memoryReadout * (word.map (twoStageSourceGenerator packages)).prod :=
  operator_word_intertwines _ _ _ (twoStageGenerator_readout packages) word

/-- All finite source words return through the SAME encoding, without a final
    extra operation and without finite/countable restrictions on the family I. -/
theorem twoStage_words_encode [Fintype A] [DecidableEq A]
    (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    lensMatrix (memoryEncode (A := A)) * (word.map (twoStageTargetGenerator packages)).prod =
      (word.map (twoStageSourceGenerator packages)).prod * lensMatrix memoryEncode := by
  induction word with
  | nil => simp
  | cons o word ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← Matrix.mul_assoc,twoStageGenerator_encode,Matrix.mul_assoc,ih,← Matrix.mul_assoc]

/-- Complete joint source-boundary path law, including all zero coordinates.
    Atomic internal sampling/reset stages are not additional source boundaries. -/
theorem twoStage_operator_path_law [Fintype A] [DecidableEq A]
    (ρ : A → ℝ) (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    finitePush (pathLens memoryReadout (word.length + 1))
      (operatorPathWeight (finitePush memoryEncode ρ) (twoStageTargetGenerator packages) word) =
        operatorPathWeight ρ (twoStageSourceGenerator packages) word := by
  rw [operatorPathWeight_push_lumping memoryReadout _ _ (twoStageGenerator_readout packages)]
  rw [finitePush_section memoryEncode memoryReadout memoryEncode_section]

theorem twoStage_operator_observed_path_law {B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] (f : A → B) (ρ : A → ℝ) (packages : I → Matrix A A ℝ)
    (word : List (Option I)) :
    finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
      (operatorPathWeight (finitePush memoryEncode ρ) (twoStageTargetGenerator packages) word) =
        finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (twoStageSourceGenerator packages) word) := by
  rw [operator_observed_path_law f memoryReadout _ _ (twoStageGenerator_readout packages)]
  rw [finitePush_section memoryEncode memoryReadout memoryEncode_section]

/-- Extended observed boundary-path KL for every word, including infinity.
    This does not assert physical audit equality inside the TWO stages. -/
theorem twoStage_operator_observed_path_arrow {B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A → B) (ρ : A → ℝ)
    (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    finitePathArrow (word.length + 1)
      (finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
        (operatorPathWeight (finitePush memoryEncode ρ) (twoStageTargetGenerator packages) word)) =
      finitePathArrow (word.length + 1)
        (finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (twoStageSourceGenerator packages) word)) := by
  rw [twoStage_operator_observed_path_law f ρ packages word]

theorem identity_kernel_detailedBalance {Z : Type*} [DecidableEq Z] (ρ : Z → ℝ) :
    DetailedBalance ρ (1 : Matrix Z Z ℝ) := by
  intro x y
  by_cases he : x = y
  · subst y
    rfl
  · simp [he,Ne.symm he]

theorem identity_kernel_all_arrows_zero {Z : Type*} [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z) (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight ρ (1 : Matrix Z Z ℝ) T) = 0 :=
  detailedBalance_pathArrow_zero _ _ hρ stochastic_one (identity_kernel_detailedBalance ρ) T

/-- FULL physical FREE audit preserved at every horizon and every actual
    encoded initial law. Identity free dynamics remain an explicit source scope. -/
theorem twoStage_full_free_path_arrow [Fintype A] [DecidableEq A]
    (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a) (T : ℕ) :
    finitePathArrow (T + 1)
      (markovPathWeight (finitePush memoryEncode ρ) (1 : Matrix (A × A) (A × A) ℝ) T) =
        finitePathArrow (T + 1) (markovPathWeight ρ (1 : Matrix A A ℝ) T) := by
  rw [identity_kernel_all_arrows_zero _ (finitePush_nonneg _ hρ),
    identity_kernel_all_arrows_zero _ hρ]

theorem twoStage_carrier_card [Fintype A] : Fintype.card (A × A) = Fintype.card A ^ 2 := by
  simp [Fintype.card_prod,pow_two]

end SPT
