import SPT.MutualCompilation
import SPT.OperatorPath

namespace SPT

universe u v
variable {A : Type u}

/-- Sample a source row into the second register, retaining its first register
    as the prototype's actual fiber. E is explicit admitted operation data. -/
def twoStagePrototype [DecidableEq A] (E : Matrix A A ℝ) : Matrix A (A × A) ℝ :=
  fun a z => if z.1 = a then E a z.2 else 0

theorem twoStagePrototype_stochastic [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) : Stochastic (twoStagePrototype E) := by
  constructor
  · intro a z
    unfold twoStagePrototype
    split_ifs
    · exact hE.1 _ _
    · exact le_refl 0
  · intro a
    simp only [Fintype.sum_prod_type,twoStagePrototype]
    simp [hE.2]

theorem twoStagePrototype_supported [DecidableEq A]
    (E : Matrix A A ℝ) (a : A) (z : A × A) (hn : Prod.fst z ≠ a) :
    twoStagePrototype E a z = 0 := by simp [twoStagePrototype,hn]

/-- The sampled source row is recovered by the actual second-register lens. -/
theorem twoStagePrototype_sample [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    twoStagePrototype E * lensMatrix (Prod.snd : A × A → A) = E := by
  ext a c
  simp [Matrix.mul_apply,Fintype.sum_prod_type,twoStagePrototype,lensMatrix]

theorem twoStage_diagonal_sample_section [Fintype A] [DecidableEq A] :
    lensMatrix (memoryEncode (A := A)) * lensMatrix (Prod.snd : A × A → A) = 1 := by
  rw [lensMatrix_comp]
  ext a c
  simp [lensMatrix,memoryEncode,Matrix.one_apply]

theorem twoStage_diagonal_sample_supported [DecidableEq A]
    (a : A) (z : A × A) (hn : Prod.snd z ≠ a) : lensMatrix memoryEncode a z = 0 := by
  by_cases he : memoryEncode a = z
  · subst z
    exact False.elim (hn rfl)
  · simp [lensMatrix,he]

/-- Each atomic stage is ACTUALLY empirical at positive horizon one, with the
    SAME autonomous physical identity dynamics on A x A. -/
noncomputable def twoStageFirst [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    Matrix (A × A) (A × A) ℝ :=
  (1 : Matrix (A × A) (A × A) ℝ) ^ 1 * lensMatrix memoryReadout * twoStagePrototype E

noncomputable def twoStageSecond [Fintype A] [DecidableEq A] : Matrix (A × A) (A × A) ℝ :=
  (1 : Matrix (A × A) (A × A) ℝ) ^ 1 * lensMatrix (Prod.snd : A × A → A) *
    lensMatrix memoryEncode

noncomputable def twoStagePackage [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    Matrix (A × A) (A × A) ℝ := twoStageFirst E * twoStageSecond

theorem twoStageFirst_stochastic [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) : Stochastic (twoStageFirst E) :=
  empirical_stochastic stochastic_one memoryReadout (twoStagePrototype_stochastic E hE) 1

theorem twoStageSecond_stochastic [Fintype A] [DecidableEq A] :
    Stochastic (twoStageSecond (A := A)) :=
  empirical_stochastic stochastic_one Prod.snd (lensMatrix_stochastic memoryEncode) 1

/-- The first stage is idempotent even when the admitted stochastic E is not. -/
theorem twoStageFirst_idempotent [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) : twoStageFirst E * twoStageFirst E = twoStageFirst E := by
  simp only [twoStageFirst,one_pow]
  apply matrix_packaging_idempotent_of_retention
  rw [Matrix.mul_one]
  exact fiberLift_right_inverse memoryReadout (twoStagePrototype E)
    (twoStagePrototype_stochastic E hE) (twoStagePrototype_supported E)

theorem twoStageSecond_idempotent [Fintype A] [DecidableEq A] :
    twoStageSecond (A := A) * twoStageSecond = twoStageSecond := by
  simp only [twoStageSecond,one_pow]
  apply matrix_packaging_idempotent_of_retention
  rw [Matrix.mul_one,twoStage_diagonal_sample_section]

/-- The WHOLE composite is derived, rather than supplied as a target matrix:
    actual two-stage empirical multiplication yields Q_current E C_diagonal. -/
theorem twoStagePackage_canonical [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    twoStagePackage E = canonicalPackage (lensMatrix memoryReadout) (lensMatrix memoryEncode) E := by
  simp only [twoStagePackage,twoStageFirst,twoStageSecond,one_pow,Matrix.one_mul,
    canonicalPackage,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (twoStagePrototype E),twoStagePrototype_sample]

theorem twoStagePackage_stochastic [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) : Stochastic (twoStagePackage E) :=
  stochastic_mul (twoStageFirst_stochastic E hE) twoStageSecond_stochastic

theorem twoStagePackage_idempotent [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hid : E * E = E) : twoStagePackage E * twoStagePackage E = twoStagePackage E := by
  rw [twoStagePackage_canonical]
  exact canonicalPackage_idempotent _ _ E memoryEncode_readout_matrix hid

theorem twoStagePackage_readout [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    twoStagePackage E * lensMatrix memoryReadout = lensMatrix memoryReadout * E := by
  rw [twoStagePackage_canonical]
  exact canonicalPackage_readout _ _ E memoryEncode_readout_matrix

theorem twoStagePackage_encode [Fintype A] [DecidableEq A] (E : Matrix A A ℝ) :
    lensMatrix (memoryEncode (A := A)) * twoStagePackage E = E * lensMatrix memoryEncode := by
  rw [twoStagePackage_canonical]
  exact canonicalPackage_encode _ _ E memoryEncode_readout_matrix

/-- Every law-array equivalence is preserved/reflected; probability laws are
    a special case. This is stronger than reflection only on point inputs. -/
theorem twoStagePackage_law_reflection {Y : Type*} [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (p q : Matrix Y A ℝ) :
    (p * lensMatrix (memoryEncode (A := A))) * twoStagePackage E =
      (q * lensMatrix (memoryEncode (A := A))) * twoStagePackage E ↔ p * E = q * E := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,twoStagePackage_encode]
  simpa only [Matrix.mul_assoc] using memory_encoded_law_equality (p * E) (q * E)

/-- Actual function-level morphisms on ALL target probability laws. This avoids
    the canonical-image-only defect of destination-resampling's readout. -/
theorem twoStagePackage_readout_respecting [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) :
    PackagingRespecting (stochasticLawMap (twoStagePackage E) (twoStagePackage_stochastic E hE))
      (stochasticLawMap E hE) (stochasticLawMap (lensMatrix memoryReadout) (lensMatrix_stochastic _)) :=
  stochasticLawMap_packagingRespecting _ _ _ _ _ _ (twoStagePackage_readout E)

theorem twoStagePackage_encode_respecting [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) :
    PackagingRespecting (stochasticLawMap E hE)
      (stochasticLawMap (twoStagePackage E) (twoStagePackage_stochastic E hE))
      (stochasticLawMap (lensMatrix memoryEncode) (lensMatrix_stochastic _)) :=
  stochasticLawMap_packagingRespecting _ _ _ _ _ _ (twoStagePackage_encode E).symm

/-- Actual inverse packaging quotient maps between the source and ALL target
    probability laws, with representative equations. The target operations are
    the derived two-stage composites, not postulated canonical forms. -/
theorem twoStagePackage_probability_quotients [Fintype A] [DecidableEq A]
    (E : Matrix A A ℝ) (hE : Stochastic E) :
    ∃ q : Quotient (packSetoid (stochasticLawMap E hE)) ≃
      Quotient (packSetoid (stochasticLawMap (twoStagePackage E) (twoStagePackage_stochastic E hE))),
      (∀ μ, q (Quotient.mk _ μ) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryEncode (A := A))) (lensMatrix_stochastic _) μ)) ∧
      (∀ ν, q.symm (Quotient.mk _ ν) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryReadout (A := A))) (lensMatrix_stochastic _) ν)) := by
  apply packagingRespecting_mutual_quotients
  · exact twoStagePackage_encode_respecting E hE
  · exact twoStagePackage_readout_respecting E hE
  · intro μ
    apply Subtype.ext
    change ((μ.val * lensMatrix memoryEncode) * lensMatrix memoryReadout) * E = μ.val * E
    rw [Matrix.mul_assoc μ.val,memoryEncode_readout_matrix,Matrix.mul_one]
  · intro ν
    apply Subtype.ext
    change ((ν.val * lensMatrix memoryReadout) * lensMatrix memoryEncode) * twoStagePackage E =
      ν.val * twoStagePackage E
    have ha : (lensMatrix (memoryReadout (A := A)) * lensMatrix memoryEncode) *
        twoStagePackage E = twoStagePackage E := by
      rw [twoStagePackage_canonical]
      exact canonicalIdentity_absorbs_package _ _ E memoryEncode_readout_matrix
    calc
      _ = ν.val * ((lensMatrix memoryReadout * lensMatrix memoryEncode) * twoStagePackage E) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha]

end SPT
