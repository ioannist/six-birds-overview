import SPT.TwoStageWords

namespace SPT

universe u v
variable {A : Type u} {I : Type v}

/-- The old register is the supported prototype fiber. The sampled source
    package output becomes the current register. -/
def memoryTwoPrototype [DecidableEq A] (E : Matrix A A ℝ) : Matrix A (A × A) ℝ :=
  fun a z => if z.2 = a then E a z.1 else 0

theorem memoryTwoPrototype_stochastic [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) : Stochastic (memoryTwoPrototype E) := by
  constructor
  · intro a z
    unfold memoryTwoPrototype
    split_ifs
    · exact hE.1 _ _
    · exact le_refl 0
  · intro a
    simp only [Fintype.sum_prod_type,memoryTwoPrototype]
    simp [hE.2]

theorem memoryTwoPrototype_supported [DecidableEq A]
    (E : Matrix A A ℝ) (a : A) (z : A × A) (hn : Prod.snd z ≠ a) :
    memoryTwoPrototype E a z = 0 := by simp [memoryTwoPrototype,hn]

theorem memoryTwoPrototype_current [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    memoryTwoPrototype E * lensMatrix memoryReadout = E := by
  ext a c
  simp [Matrix.mul_apply,Fintype.sum_prod_type,memoryTwoPrototype,lensMatrix,memoryReadout]

/-- Actual physical evolution retains the pre-evolution current input in its
    old register. This bridge uses the stochastic SOURCE row normalization. -/
theorem memoryKernel_old_readout [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) :
    memoryKernel P * lensMatrix (Prod.snd : A × A → A) = lensMatrix memoryReadout := by
  ext z a
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,memoryKernel,lensMatrix,memoryReadout]
  by_cases he : z.1 = a
  · simp [he,hP.2]
  · simp [he]

noncomputable def memoryTwoFirst [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) : Matrix (A × A) (A × A) ℝ :=
  memoryKernel P ^ 1 * lensMatrix (Prod.snd : A × A → A) * memoryTwoPrototype E

noncomputable def memoryTwoSecond [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) : Matrix (A × A) (A × A) ℝ :=
  memoryKernel P ^ 1 * lensMatrix (Prod.snd : A × A → A) * lensMatrix memoryEncode

noncomputable def memoryTwoPackage [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) : Matrix (A × A) (A × A) ℝ :=
  memoryTwoFirst P E * memoryTwoSecond P

theorem memoryTwoFirst_stochastic [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hE : Stochastic E) :
    Stochastic (memoryTwoFirst P E) :=
  empirical_stochastic (memoryKernel_stochastic P hP) Prod.snd
    (memoryTwoPrototype_stochastic E hE) 1

theorem memoryTwoSecond_stochastic [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) : Stochastic (memoryTwoSecond P) :=
  empirical_stochastic (memoryKernel_stochastic P hP) Prod.snd (lensMatrix_stochastic memoryEncode) 1

/-- The first empirical stage's actual matrix is memoryKernel E, which is
    generally NOT idempotent, even when E is. This is an internal stage, not
    a claim of exact packaged objects at the intermediate clock. -/
theorem memoryTwoFirst_actual [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) : memoryTwoFirst P E = memoryKernel E := by
  rw [memoryTwoFirst,pow_one,memoryKernel_old_readout P hP]
  ext z w
  simp [Matrix.mul_apply,lensMatrix,memoryReadout,memoryTwoPrototype,memoryKernel]
  by_cases he : z.1 = w.2 <;> simp_all

theorem memoryTwoSecond_actual [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) :
    memoryTwoSecond P = lensMatrix memoryReadout * lensMatrix memoryEncode := by
  rw [memoryTwoSecond,pow_one,memoryKernel_old_readout P hP]

theorem memoryTwoSecond_idempotent [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) : memoryTwoSecond P * memoryTwoSecond P = memoryTwoSecond P := by
  rw [memoryTwoSecond_actual P hP]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lensMatrix memoryEncode),memoryEncode_readout_matrix,Matrix.one_mul]

/-- ANY admitted stochastic source package, with TWO actual supported positive-
    horizon empirical stages, returns the same canonical form independently of
    the source dynamics P. The kernel depends only on P; prototypes contain E. -/
theorem memoryTwoPackage_canonical [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) :
    memoryTwoPackage P E = twoStagePackage E := by
  rw [memoryTwoPackage,memoryTwoFirst_actual P E hP,memoryTwoSecond_actual P hP,
    ← Matrix.mul_assoc,memoryKernel_readout E,twoStagePackage_canonical]
  rfl

theorem memoryTwoPackage_stochastic [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hE : Stochastic E) :
    Stochastic (memoryTwoPackage P E) :=
  stochastic_mul (memoryTwoFirst_stochastic P E hP hE) (memoryTwoSecond_stochastic P hP)

theorem memoryTwoPackage_idempotent [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hid : E * E = E) :
    memoryTwoPackage P E * memoryTwoPackage P E = memoryTwoPackage P E := by
  rw [memoryTwoPackage_canonical P E hP]
  exact twoStagePackage_idempotent E hid

theorem memoryTwoPackage_readout [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) :
    memoryTwoPackage P E * lensMatrix memoryReadout = lensMatrix memoryReadout * E := by
  rw [memoryTwoPackage_canonical P E hP]
  exact twoStagePackage_readout E

theorem memoryTwoPackage_encode [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) :
    lensMatrix (memoryEncode (A := A)) * memoryTwoPackage P E = E * lensMatrix memoryEncode := by
  rw [memoryTwoPackage_canonical P E hP]
  exact twoStagePackage_encode E

theorem memoryTwoPackage_law_reflection {Y : Type*} [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (p q : Matrix Y A ℝ) :
    (p * lensMatrix (memoryEncode (A := A))) * memoryTwoPackage P E =
      (q * lensMatrix (memoryEncode (A := A))) * memoryTwoPackage P E ↔ p * E = q * E := by
  rw [memoryTwoPackage_canonical P E hP]
  exact twoStagePackage_law_reflection E p q

def memoryTwoSourceGenerator [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (packages : I → Matrix A A ℝ) : Option I → Matrix A A ℝ
  | none => P
  | some j => packages j

noncomputable def memoryTwoTargetGenerator [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (packages : I → Matrix A A ℝ) : Option I → Matrix (A × A) (A × A) ℝ
  | none => memoryKernel P
  | some j => memoryTwoPackage P (packages j)

theorem memoryTwoGenerator_readout [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → Matrix A A ℝ) (o : Option I) :
    memoryTwoTargetGenerator P packages o * lensMatrix memoryReadout =
      lensMatrix memoryReadout * memoryTwoSourceGenerator P packages o := by
  cases o with
  | none => exact memoryKernel_readout P
  | some j => exact memoryTwoPackage_readout P _ hP

theorem memoryTwo_words_readout [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → Matrix A A ℝ)
    (word : List (Option I)) :
    (word.map (memoryTwoTargetGenerator P packages)).prod * lensMatrix memoryReadout =
      lensMatrix memoryReadout * (word.map (memoryTwoSourceGenerator P packages)).prod :=
  operator_word_intertwines _ _ _ (memoryTwoGenerator_readout P hP packages) word

/-- Source words return through an actual two-stage identity endpoint. Unlike
    the identity-dynamics variant, intervening free steps need this endpoint. -/
theorem memoryTwo_words_canonical_return [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → Matrix A A ℝ)
    (word : List (Option I)) :
    lensMatrix (memoryEncode (A := A)) * (word.map (memoryTwoTargetGenerator P packages)).prod *
      memoryTwoPackage P (1 : Matrix A A ℝ) =
        (word.map (memoryTwoSourceGenerator P packages)).prod * lensMatrix memoryEncode := by
  rw [memoryTwoPackage_canonical P _ hP,twoStagePackage_canonical]
  simp only [canonicalPackage,Matrix.mul_one]
  calc
    _ = (lensMatrix memoryEncode *
      ((word.map (memoryTwoTargetGenerator P packages)).prod * lensMatrix memoryReadout)) *
        lensMatrix memoryEncode := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [memoryTwo_words_readout P hP packages word,← Matrix.mul_assoc,
        memoryEncode_readout_matrix,Matrix.one_mul]

/-- All finite source-family words have their complete observed boundary path
    law, without ANY family-size assumption. Stochasticity gives the probability
    interpretation separately; the path identity is stronger algebraically. -/
theorem memoryTwo_operator_path_law [Fintype A] [DecidableEq A]
    (ρ : A → ℝ) (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    finitePush (pathLens memoryReadout (word.length + 1))
      (operatorPathWeight (finitePush memoryEncode ρ) (memoryTwoTargetGenerator P packages) word) =
        operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word := by
  rw [operatorPathWeight_push_lumping memoryReadout _ _ (memoryTwoGenerator_readout P hP packages)]
  rw [finitePush_section memoryEncode memoryReadout memoryEncode_section]

theorem memoryTwoSourceGenerator_stochastic [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j)) :
    ∀ o, Stochastic (memoryTwoSourceGenerator P packages o) := by
  intro o
  cases o with
  | none => exact hP
  | some j => exact hE j

theorem memoryTwoTargetGenerator_stochastic [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j)) :
    ∀ o, Stochastic (memoryTwoTargetGenerator P packages o) := by
  intro o
  cases o with
  | none => exact memoryKernel_stochastic P hP
  | some j => exact memoryTwoPackage_stochastic P _ hP (hE j)

theorem memoryTwo_operator_observed_path_law {B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] (f : A → B) (ρ : A → ℝ) (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (word : List (Option I)) :
    finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
      (operatorPathWeight (finitePush memoryEncode ρ) (memoryTwoTargetGenerator P packages) word) =
        finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word) := by
  rw [operator_observed_path_law f memoryReadout _ _ (memoryTwoGenerator_readout P hP packages)]
  rw [finitePush_section memoryEncode memoryReadout memoryEncode_section]

/-- Complete observed macro-boundary KL, including singular laws. Internal
    first-stage boundaries and full hidden physical audits are not identified. -/
theorem memoryTwo_operator_observed_path_arrow {B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A → B) (ρ : A → ℝ)
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → Matrix A A ℝ)
    (word : List (Option I)) :
    finitePathArrow (word.length + 1)
      (finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
        (operatorPathWeight (finitePush memoryEncode ρ) (memoryTwoTargetGenerator P packages) word)) =
      finitePathArrow (word.length + 1)
        (finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word)) := by
  rw [memoryTwo_operator_observed_path_law f ρ P hP packages word]

theorem memoryTwoPackage_readout_respecting [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hE : Stochastic E) :
    PackagingRespecting (stochasticLawMap (memoryTwoPackage P E) (memoryTwoPackage_stochastic P E hP hE))
      (stochasticLawMap E hE) (stochasticLawMap (lensMatrix memoryReadout) (lensMatrix_stochastic _)) :=
  stochasticLawMap_packagingRespecting _ _ _ _ _ _ (memoryTwoPackage_readout P E hP)

theorem memoryTwoPackage_encode_respecting [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hE : Stochastic E) :
    PackagingRespecting (stochasticLawMap E hE)
      (stochasticLawMap (memoryTwoPackage P E) (memoryTwoPackage_stochastic P E hP hE))
      (stochasticLawMap (lensMatrix memoryEncode) (lensMatrix_stochastic _)) :=
  stochasticLawMap_packagingRespecting _ _ _ _ _ _ (memoryTwoPackage_encode P E hP).symm

theorem memoryTwoPackage_probability_quotients [Fintype A] [DecidableEq A]
    (P E : Matrix A A ℝ) (hP : Stochastic P) (hE : Stochastic E) :
    ∃ q : Quotient (packSetoid (stochasticLawMap E hE)) ≃
      Quotient (packSetoid (stochasticLawMap (memoryTwoPackage P E) (memoryTwoPackage_stochastic P E hP hE))),
      (∀ μ, q (Quotient.mk _ μ) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryEncode (A := A))) (lensMatrix_stochastic _) μ)) ∧
      (∀ ν, q.symm (Quotient.mk _ ν) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryReadout (A := A))) (lensMatrix_stochastic _) ν)) := by
  apply packagingRespecting_mutual_quotients
  · exact memoryTwoPackage_encode_respecting P E hP hE
  · exact memoryTwoPackage_readout_respecting P E hP hE
  · intro μ
    apply Subtype.ext
    change ((μ.val * lensMatrix memoryEncode) * lensMatrix memoryReadout) * E = μ.val * E
    rw [Matrix.mul_assoc μ.val,memoryEncode_readout_matrix,Matrix.mul_one]
  · intro ν
    apply Subtype.ext
    change ((ν.val * lensMatrix memoryReadout) * lensMatrix memoryEncode) * memoryTwoPackage P E =
      ν.val * memoryTwoPackage P E
    have ha : (lensMatrix (memoryReadout (A := A)) * lensMatrix memoryEncode) *
        memoryTwoPackage P E = memoryTwoPackage P E := by
      rw [memoryTwoPackage_canonical P E hP,twoStagePackage_canonical]
      exact canonicalIdentity_absorbs_package _ _ E memoryEncode_readout_matrix
    calc
      _ = ν.val * ((lensMatrix memoryReadout * lensMatrix memoryEncode) * memoryTwoPackage P E) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha]

end SPT
