import QuantitativeClosures.Completion.ScalarPaths
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace QuantitativeClosures.Completion
noncomputable section
open ContinuousLinearMap
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Empty input propagation is the retained projection. -/
def full (P : E →L[𝕜] E) (T : ℕ → E →L[𝕜] E) : ℕ → E →L[𝕜] E
  | 0 => P
  | n+1 => T n * full P T n

def retained (P : E →L[𝕜] E) (T : ℕ → E →L[𝕜] E) : ℕ → E →L[𝕜] E
  | 0 => P
  | n+1 => (P * T n * P) * retained P T n

def compressed (P : E →L[𝕜] E) (T : ℕ → E →L[𝕜] E) (n : ℕ) := P * full P T n
def hidden (P : E →L[𝕜] E) (T : ℕ → E →L[𝕜] E) (n : ℕ) := (1-P) * full P T n

theorem compressed_step (P : E →L[𝕜] E) (hP : P*P=P)
    (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    compressed P T (n+1) = (P*T n*P)*compressed P T n +
      (P*T n*(1-P))*hidden P T n := by
  simp only [compressed,hidden,full]
  simp only [mul_sub,sub_mul,mul_one,one_mul]
  have hp (X : E →L[𝕜] E) : P*(P*X)=P*X := by rw [← mul_assoc,hP]
  simp only [mul_assoc,hp]
  noncomm_ring

theorem hidden_step (P : E →L[𝕜] E) (hP : P*P=P)
    (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    hidden P T (n+1) = ((1-P)*T n*P)*compressed P T n +
      ((1-P)*T n*(1-P))*hidden P T n := by
  simp only [compressed,hidden,full]
  simp only [mul_sub,sub_mul,mul_one,one_mul]
  have hp (X : E →L[𝕜] E) : P*(P*X)=P*X := by rw [← mul_assoc,hP]
  simp only [mul_assoc,hp]
  noncomm_ring

theorem error_step (P : E →L[𝕜] E) (hP : P*P=P)
    (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    compressed P T (n+1) - retained P T (n+1) =
      (P*T n*P)*(compressed P T n-retained P T n) +
      (P*T n*(1-P))*hidden P T n := by
  rw [compressed_step P hP]
  simp only [retained, mul_sub]
  abel

/-- The opposite cross block is derived by taking adjoints. -/
theorem cross_adjoint (P T : E →L[𝕜] E) (hP : IsSelfAdjoint P)
    (hT : IsSelfAdjoint T) : star (P*T*(1-P)) = (1-P)*T*P := by
  simp [star_mul,star_sub,star_one,hP.star_eq,hT.star_eq,mul_assoc]

theorem cross_norm (P T : E →L[𝕜] E) (hP : IsSelfAdjoint P)
    (hT : IsSelfAdjoint T) : ‖(1-P)*T*P‖ = ‖P*T*(1-P)‖ := by
  rw [← cross_adjoint P T hP hT]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Simultaneous induction on actual operator norms, with only block norm inputs. -/
theorem simultaneous_bounds (P : E →L[𝕜] E) (hPP : P*P=P)
    (hPnorm : ‖P‖ ≤ 1) (hPself : IsSelfAdjoint P)
    (T : ℕ → E →L[𝕜] E) (hT : ∀ n, IsSelfAdjoint (T n))
    (b : ℕ → Rates)
    (hr : ∀ n, ‖P*T n*P‖ ≤ (b n).r)
    (hs : ∀ n, ‖(1-P)*T n*(1-P)‖ ≤ (b n).s)
    (he : ∀ n, ‖P*T n*(1-P)‖ ≤ (b n).e) (n : ℕ) :
    ‖compressed P T n‖ ≤ column b n 0 ∧
    ‖hidden P T n‖ ≤ column b n 1 ∧
    ‖compressed P T n-retained P T n‖ ≤ excursion b n := by
  induction n with
  | zero =>
    simp [compressed,hidden,full,retained,column,excursion,sub_mul,hPP,hPnorm]
  | succ n ih =>
    have cross : ‖(1-P)*T n*P‖ ≤ (b n).e := by
      rw [cross_norm P (T n) hPself (hT n)]; exact he n
    have product_bound (A X : E →L[𝕜] E) (a x : ℝ)
        (ha : ‖A‖ ≤ a) (hx : ‖X‖ ≤ x) (hna : 0 ≤ a) : ‖A*X‖ ≤ a*x :=
      (norm_mul_le A X).trans (mul_le_mul ha hx (norm_nonneg X) hna)
    refine ⟨?_,?_,?_⟩
    · rw [compressed_step P hPP]
      exact (norm_add_le _ _).trans (add_le_add
        (product_bound _ _ _ _ (hr n) ih.1 (b n).hr)
        (product_bound _ _ _ _ (he n) ih.2.1 (b n).he))
    · rw [hidden_step P hPP]
      exact (norm_add_le _ _).trans (add_le_add
        (product_bound _ _ _ _ cross ih.1 (b n).he)
        (product_bound _ _ _ _ (hs n) ih.2.1 (b n).hs))
    · rw [error_step P hPP]
      exact (norm_add_le _ _).trans (add_le_add
        (product_bound _ _ _ _ (hr n) ih.2.2 (b n).hr)
        (product_bound _ _ _ _ (he n) ih.2.1 (b n).he))

/-- Complete-subspace and closed-subspace hypotheses are equivalent in this Hilbert space. -/
theorem submodule_complete_iff_closed (K : Submodule 𝕜 E) :
    CompleteSpace K ↔ IsClosed (K : Set E) := by
  constructor
  · intro hK
    exact (completeSpace_coe_iff_isComplete.mp hK).isClosed
  · intro hK
    exact hK.completeSpace_coe

/-- General real/complex Hilbert envelope for the actual projection onto a closed subspace. -/
theorem hilbert_envelope (K : Submodule 𝕜 E) [CompleteSpace K]
    (T : ℕ → E →L[𝕜] E) (hT : ∀ n, IsSelfAdjoint (T n))
    (b : ℕ → Rates)
    (hr : ∀ n, ‖K.starProjection*T n*K.starProjection‖ ≤ (b n).r)
    (hs : ∀ n, ‖(1-K.starProjection)*T n*(1-K.starProjection)‖ ≤ (b n).s)
    (he : ∀ n, ‖K.starProjection*T n*(1-K.starProjection)‖ ≤ (b n).e)
    (n : ℕ) :
    ‖compressed K.starProjection T n-retained K.starProjection T n‖ ≤
      comparisonProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r := by
  rw [product_column,← retainedScalar_product,← excursion_eq]
  have hp : ‖K.starProjection‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (fun x => by simpa using K.norm_starProjection_apply_le x)
  exact (simultaneous_bounds K.starProjection K.isIdempotentElem_starProjection
    hp (isSelfAdjoint_starProjection K) T hT b hr hs he n).2.2

/-- Right-to-left ordered product, with ambient identity only at zero. -/
def operatorProduct (T : ℕ → E →L[𝕜] E) : ℕ → E →L[𝕜] E
  | 0 => 1
  | n+1 => T n * operatorProduct T n

theorem full_product (P : E →L[𝕜] E) (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    full P T n = operatorProduct T n * P := by
  induction n with
  | zero => simp [full,operatorProduct]
  | succ n ih => simp only [full,operatorProduct,ih,mul_assoc]

theorem retained_product (P : E →L[𝕜] E) (hPP : P*P=P)
    (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    retained P T (n+1) = operatorProduct (fun j => P*T j*P) (n+1) := by
  induction n with
  | zero => simp only [retained,operatorProduct,mul_one]; rw [mul_assoc, hPP]
  | succ n ih =>
    change (P*T (n+1)*P)*retained P T (n+1) =
      (P*T (n+1)*P)*operatorProduct (fun j => P*T j*P) (n+1)
    rw [ih]

theorem empty_prefix (P : E →L[𝕜] E) (hPP : P*P=P) (T : ℕ → E →L[𝕜] E) :
    compressed P T 0 = P ∧ retained P T 0 = P ∧ hidden P T 0 = 0 := by
  simp [compressed,retained,hidden,full,sub_mul,hPP]

/-- Projection and complementary projection algebra derived from the subspace. -/
theorem projection_algebra (K : Submodule 𝕜 E) [CompleteSpace K] :
    K.starProjection*K.starProjection=K.starProjection ∧
    (1-K.starProjection)*(1-K.starProjection)=1-K.starProjection ∧
    K.starProjection*(1-K.starProjection)=0 ∧
    (1-K.starProjection)*K.starProjection=0 ∧
    K.starProjection+(1-K.starProjection)=1 ∧
    ‖K.starProjection‖ ≤ 1 ∧ ‖1-K.starProjection‖ ≤ 1 ∧
    IsSelfAdjoint K.starProjection ∧ IsSelfAdjoint (1-K.starProjection) := by
  have pp : K.starProjection*K.starProjection=K.starProjection := K.isIdempotentElem_starProjection
  have hn (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] : ‖V.starProjection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using V.norm_starProjection_apply_le x)
  have hq : (1-K.starProjection : E →L[𝕜] E) = Kᗮ.starProjection := by
    have h := K.id_eq_sum_starProjection_self_orthogonalComplement
    change 1 = K.starProjection + Kᗮ.starProjection at h
    rw [h]; abel
  refine ⟨pp,?_,?_,?_,?_,hn K,?_,isSelfAdjoint_starProjection K,?_⟩
  · simp only [mul_sub,sub_mul,mul_one,one_mul,pp]; abel
  · simp [mul_sub,pp]
  · simp [sub_mul,pp]
  · abel
  · rw [hq]; exact hn Kᗮ
  · rw [hq]; exact isSelfAdjoint_starProjection Kᗮ


/-- Literal usual ordered-products form at every positive prefix. -/
theorem hilbert_positive_prefix (K : Submodule 𝕜 E) [CompleteSpace K]
    (T : ℕ → E →L[𝕜] E) (hT : ∀ n, IsSelfAdjoint (T n)) (b : ℕ → Rates)
    (hr : ∀ n, ‖K.starProjection*T n*K.starProjection‖ ≤ (b n).r)
    (hs : ∀ n, ‖(1-K.starProjection)*T n*(1-K.starProjection)‖ ≤ (b n).s)
    (he : ∀ n, ‖K.starProjection*T n*(1-K.starProjection)‖ ≤ (b n).e) (n : ℕ) :
    ‖K.starProjection*operatorProduct T (n+1)*K.starProjection -
      operatorProduct (fun j => K.starProjection*T j*K.starProjection) (n+1)‖ ≤
      comparisonProduct b (n+1) 0 0 - ∏ j ∈ Finset.range (n+1),(b j).r := by
  have h := hilbert_envelope K T hT b hr hs he (n+1)
  rw [compressed,full_product,← mul_assoc,
    retained_product K.starProjection K.isIdempotentElem_starProjection] at h
  exact h

end
end QuantitativeClosures.Completion
