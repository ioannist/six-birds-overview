import SixBirdsNeedles.MainCore.PositiveFactor

/-! Basis-independent extended positive trace for arbitrary bounded positive
operators, with quantitative transport and isometric inclusion identities. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsNeedles.MainCore
variable {Y Z ι κ : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

theorem positiveTrace_gram_swap (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (J : Y →L[ℝ] Z) : positiveTrace b (J† ∘L J) = positiveTrace c (J ∘L J†) := by
  calc
    positiveTrace b (J† ∘L J) = ∑' i, ∑' j, ENNReal.ofReal (⟪c j, J (b i)⟫_ℝ ^ 2) := by
      simp_rw [parseval_ennreal]
      simp only [positiveTrace, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    _ = ∑' j, ∑' i, ENNReal.ofReal (⟪b i, (J†) (c j)⟫_ℝ ^ 2) := by
      rw [ENNReal.tsum_comm]
      congr 1
      funext j
      congr 1
      funext i
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    _ = positiveTrace c (J ∘L J†) := by
      simp_rw [parseval_ennreal]
      unfold positiveTrace
      apply tsum_congr
      intro j
      congr 1
      change ‖(J†) (c j)‖ ^ 2 = ⟪c j, J ((J†) (c j))⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left J ((J†) (c j)) (c j),
        real_inner_self_eq_norm_sq]

theorem positiveTrace_factor_basis_independent {κ' : Type*}
    (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ' ℝ Y) (J : Y →L[ℝ] Z) :
    positiveTrace b (J† ∘L J) = positiveTrace c (J† ∘L J) := by
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ Z
  rw [positiveTrace_gram_swap b d J, positiveTrace_gram_swap c d J]

/-- Positive trace is basis independent for every bounded positive operator,
including infinite trace, without a pre-supplied Gram factor. -/
theorem positiveTrace_basis_independent (b : HilbertBasis ι ℝ Y)
    (c : HilbertBasis κ ℝ Y) (A : Y →L[ℝ] Y) (hA : A.IsPositive) :
    positiveTrace b A = positiveTrace c A := by
  apply positive_gram_induction (fun A => positiveTrace b A = positiveTrace c A) ?_ A hA
  intro H _ _ _ J
  exact positiveTrace_factor_basis_independent b c J

theorem positiveTrace_gram (b : HilbertBasis ι ℝ Y) (J : Y →L[ℝ] Z) :
    positiveTrace b (J† ∘L J) = ∑' i, ENNReal.ofReal (‖J (b i)‖ ^ 2) := by
  simp only [positiveTrace, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem positiveTrace_coGram (c : HilbertBasis κ ℝ Z) (J : Y →L[ℝ] Z) :
    positiveTrace c (J ∘L J†) = ∑' i, ENNReal.ofReal (‖(J†) (c i)‖ ^ 2) := by
  unfold positiveTrace
  apply tsum_congr
  intro i
  congr 1
  change ⟪c i, J ((J†) (c i))⟫_ℝ = ‖(J†) (c i)‖ ^ 2
  rw [← ContinuousLinearMap.adjoint_inner_left J ((J†) (c i)) (c i),
    real_inner_self_eq_norm_sq]

/-- General trace transport pays exactly the squared operator norm. Extended
traces retain the zero-map/infinite-source boundary rather than applying toReal. -/
theorem positiveTrace_transport_le (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (T : Y →L[ℝ] Z) :
    positiveTrace c (T ∘L A ∘L T†) ≤ ENNReal.ofReal (‖T‖ ^ 2) * positiveTrace b A := by
  apply positive_gram_induction
    (fun A => positiveTrace c (T ∘L A ∘L T†) ≤
      ENNReal.ofReal (‖T‖ ^ 2) * positiveTrace b A) ?_ A hA
  intro H _ _ _ J
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ H
  have he : T ∘L (J† ∘L J) ∘L T† = (J ∘L T†)† ∘L (J ∘L T†) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  rw [he, positiveTrace_gram_swap c d (J ∘L T†), positiveTrace_gram_swap b d J,
    positiveTrace_coGram, positiveTrace_coGram, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply]
  rw [← ENNReal.ofReal_mul (sq_nonneg ‖T‖)]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖T ((J†) (d i))‖ ^ 2 ≤ (‖T‖ * ‖(J†) (d i)‖) ^ 2 := by
      gcongr
      exact T.le_opNorm _
    _ = ‖T‖ ^ 2 * ‖(J†) (d i)‖ ^ 2 := mul_pow _ _ _

/-- An isometric inclusion preserves trace exactly, even when it is not onto
and even when the positive trace is infinite. -/
theorem positiveTrace_isometry (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (T : Y →ₗᵢ[ℝ] Z) :
    positiveTrace c (T.toContinuousLinearMap ∘L A ∘L T.toContinuousLinearMap†) =
      positiveTrace b A := by
  apply positive_gram_induction
    (fun A => positiveTrace c (T.toContinuousLinearMap ∘L A ∘L T.toContinuousLinearMap†) =
      positiveTrace b A) ?_ A hA
  intro H _ _ _ J
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ H
  have he : T.toContinuousLinearMap ∘L (J† ∘L J) ∘L T.toContinuousLinearMap† =
      (J ∘L T.toContinuousLinearMap†)† ∘L (J ∘L T.toContinuousLinearMap†) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  rw [he, positiveTrace_gram_swap c d (J ∘L T.toContinuousLinearMap†),
    positiveTrace_gram_swap b d J, positiveTrace_coGram, positiveTrace_coGram]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, T.norm_map]

/-- Finite positive trace survives every bounded transport. -/
theorem positiveTrace_transport_ne_top (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (hfinite : positiveTrace b A ≠ ⊤)
    (T : Y →L[ℝ] Z) : positiveTrace c (T ∘L A ∘L T†) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (positiveTrace_transport_le b c A hA T)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite

/-- Positive extended trace is faithful on all bounded positive operators.
The energy factor and density of the basis supply the implication to A=0. -/
theorem positiveTrace_zero_iff (b : HilbertBasis ι ℝ Y)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) : positiveTrace b A = 0 ↔ A = 0 := by
  apply positive_gram_induction (fun A => positiveTrace b A = 0 ↔ A = 0) ?_ A hA
  intro H _ _ _ J
  constructor
  · intro hz
    rw [positiveTrace_gram, ENNReal.tsum_eq_zero] at hz
    have hb (i : ι) : J (b i) = 0 := by
      have hi := ENNReal.ofReal_eq_zero.mp (hz i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J (b i))])
    have hs : Submodule.span ℝ (Set.range b) ≤ J.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hb i
    have htop : ⊤ ≤ J.ker := by
      rw [← b.dense_span]
      exact (Submodule.span ℝ (Set.range b)).topologicalClosure_minimal hs J.isClosed_ker
    have hj : J = 0 := by
      ext x
      exact htop (Submodule.mem_top)
    simp [hj]
  · intro hz
    simp [hz, positiveTrace]

omit [CompleteSpace Y] in
/-- The identity has infinite positive trace on every infinite Hilbert basis. -/
theorem positiveTrace_identity_infinite [Infinite ι] (b : HilbertBasis ι ℝ Y) :
    positiveTrace b (ContinuousLinearMap.id ℝ Y) = ⊤ := by
  have hi (i : ι) : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
    norm_num
  simp only [positiveTrace, ContinuousLinearMap.id_apply, hi, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

omit [CompleteSpace Y] in
/-- A rank-one positive budget has its exact finite trace in any Hilbert basis. -/
theorem positiveTrace_rankOne (b : HilbertBasis ι ℝ Y) (y : Y) :
    positiveTrace b (InnerProductSpace.rankOne ℝ y y) = ENNReal.ofReal (‖y‖ ^ 2) := by
  simpa only [positiveTrace, InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_comm y, pow_two] using parseval_ennreal b y

end SixBirdsNeedles.MainCore
