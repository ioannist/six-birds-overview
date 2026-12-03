import SurrogatePackaging.MatrixMaps
import SurrogatePackaging.BlockAlgebra

/-! Classical binary Schur-mask boundary, rederived at every finite complex
matrix level. Source: Connes--van Suijlekom, Lemma 3.8 and Corollary 3.9;
our CP proof uses explicit block pinching, not an assumed Schur theorem. -/
namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
variable {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]

def mask (T : Tolerance X) (A : Mat X) : Mat X :=
  fun x y => if T.r x y then A x y else 0

def maskLinear (T : Tolerance X) : Mat X →ₗ[ℂ] Mat X where
  toFun := mask T
  map_add' A B := by ext x y; by_cases h : T.r x y <;> simp [mask,h]
  map_smul' a A := by ext x y; by_cases h : T.r x y <;> simp [mask,h]

theorem mask_supported (T : Tolerance X) (A : Mat X) : mask T A ∈ support T.r := by
  intro x y h; simp [mask,h]

theorem mask_fixes_supported (T : Tolerance X) {A : Mat X} (hA : A ∈ support T.r) :
    mask T A = A := by
  ext x y; by_cases h : T.r x y
  · simp [mask,h]
  · simp [mask,h,hA x y h]

@[simp] theorem mask_idempotent (T : Tolerance X) (A : Mat X) :
    mask T (mask T A) = mask T A := mask_fixes_supported T (mask_supported T A)

theorem mask_range (T : Tolerance X) : LinearMap.range (maskLinear T) = support T.r := by
  ext A; constructor
  · rintro ⟨B,rfl⟩; exact mask_supported T B
  · intro hA; exact ⟨A,mask_fixes_supported T hA⟩

def classProjection (q : X → Q) (c : Q) : Mat X :=
  Matrix.diagonal (fun x => if q x = c then 1 else 0)

@[simp] theorem classProjection_adjoint (q : X → Q) (c : Q) :
    (classProjection q c).conjTranspose = classProjection q c := by
  ext x y
  by_cases h : x = y
  · subst y; simp [classProjection, Matrix.conjTranspose_apply]
  · simp [classProjection, Matrix.diagonal, Matrix.conjTranspose_apply, h, Ne.symm h]

def pinch (q : X → Q) (A : Mat X) : Mat X :=
  ∑ c : Q, classProjection q c * A * (classProjection q c).conjTranspose

theorem pinch_term (q : X → Q) (c : Q) (A : Mat X) (x y : X) :
    (classProjection q c * A * (classProjection q c).conjTranspose) x y =
      if q x = c ∧ q y = c then A x y else 0 := by
  rw [classProjection_adjoint]
  by_cases hx : q x = c <;> by_cases hy : q y = c <;>
    simp [classProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hx,hy]

theorem pinch_entry (q : X → Q) (A : Mat X) (x y : X) :
    pinch q A x y = if q x = q y then A x y else 0 := by
  unfold pinch
  rw [Matrix.sum_apply]
  simp_rw [pinch_term]
  rw [Finset.sum_eq_single (q x)]
  · by_cases h : q x = q y <;> simp [h, eq_comm]
  · intro c hc hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem pinch_positive (q : X → Q) {A : Mat X} (hA : A.PosSemidef) :
    (pinch q A).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro c hc
  exact hA.mul_mul_conjTranspose_same (classProjection q c)

theorem mask_eq_pinch (T : Tolerance X) (ht : Transitive T.r) (A : Mat X) :
    mask T A = @pinch X (Component T) _ _ (Fintype.ofFinite _) inferInstance
      (componentProjection T) A := by
  letI : Fintype (Component T) := Fintype.ofFinite _
  ext x y
  rw [pinch_entry]
  have hiff : componentProjection T x = componentProjection T y ↔ T.r x y :=
    (componentRelation_iff T x y).trans (Paper3.exact_recovery T ht x y)
  by_cases h : T.r x y
  · simp [mask,h,hiff.mpr h]
  · have hn := mt hiff.mp h; simp [mask,h,hn]

theorem mask_positive_of_transitive (T : Tolerance X) (ht : Transitive T.r) :
    Positive (maskLinear T) := by
  letI : Fintype (Component T) := Fintype.ofFinite _
  intro A hA
  change (mask T A).PosSemidef
  rw [mask_eq_pinch T ht]
  exact pinch_positive (componentProjection T) hA

/-- At matrix level n the same mask acts on the X coordinate only. -/
def amplifiedTolerance (T : Tolerance X) (n : ℕ) : Tolerance (Fin n × X) where
  r p q := T.r p.2 q.2
  refl p := T.refl p.2
  symm h := T.symm h

theorem amplify_mask (T : Tolerance X) (n : ℕ) (A : Mat (Fin n × X)) :
    amplify (maskLinear T) n A = mask (amplifiedTolerance T n) A := rfl

theorem mask_completelyPositive_of_transitive (T : Tolerance X) (ht : Transitive T.r) :
    CompletelyPositive (maskLinear T) := by
  intro n A hA
  rw [amplify_mask]
  exact mask_positive_of_transitive (amplifiedTolerance T n) (by intro x y z hxy hyz; exact ht hxy hyz) A hA

def allOnes : Mat X := fun _ _ => 1

theorem allOnes_positive : (allOnes (X := X)).PosSemidef := by
  simpa [allOnes, Matrix.vecMulVec] using
    Matrix.posSemidef_vecMulVec_self_star (fun _ : X => (1 : ℂ))

def pathMask3 : Mat (Fin 3) := !![1,1,0; 1,1,1; 0,1,1]

theorem pathMask3_negative_quadratic :
    star (![1,-2,1] : Fin 3 → ℂ) ⬝ᵥ (pathMask3 *ᵥ (![1,-2,1] : Fin 3 → ℂ)) = -2 := by
  norm_num [pathMask3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem pathMask3_not_positive : ¬pathMask3.PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg (![1,-2,1] : Fin 3 → ℂ)
  rw [pathMask3_negative_quadratic] at hq
  norm_num [Complex.le_def] at hq

/-- A violating triple compresses to the actual indefinite 3-by-3 path mask. -/
theorem mask_positive_implies_transitive (T : Tolerance X)
    (hpos : Positive (maskLinear T)) : Transitive T.r := by
  intro x y z hxy hyz
  by_contra hxz
  have hyx := T.symm hxy
  have hzy := T.symm hyz
  have hzx : ¬T.r z x := fun h => hxz (T.symm h)
  let e : Fin 3 → X := ![x,y,z]
  have hA := hpos allOnes allOnes_positive
  have hs := hA.submatrix e
  have he : (mask T allOnes).submatrix e e = pathMask3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mask,allOnes,Matrix.submatrix,e,pathMask3,T.refl,hxy,hyz,hyx,hzy,hxz,hzx]
  change ((mask T allOnes).submatrix e e).PosSemidef at hs
  rw [he] at hs
  exact pathMask3_not_positive hs

theorem mask_positive_iff_transitive (T : Tolerance X) :
    Positive (maskLinear T) ↔ Transitive T.r :=
  ⟨mask_positive_implies_transitive T,mask_positive_of_transitive T⟩

theorem mask_completelyPositive_iff_transitive (T : Tolerance X) :
    CompletelyPositive (maskLinear T) ↔ Transitive T.r :=
  ⟨fun h => mask_positive_implies_transitive T (completelyPositive_positive h),
    mask_completelyPositive_of_transitive T⟩

theorem SPT_T5_positive_mask_boundary (T : Tolerance X) :
    (Positive (maskLinear T) ↔ Transitive T.r) ∧
    (CompletelyPositive (maskLinear T) ↔ Transitive T.r) ∧
    (∀ A, mask T (mask T A) = mask T A) :=
  ⟨mask_positive_iff_transitive T,mask_completelyPositive_iff_transitive T,mask_idempotent T⟩

end
end SurrogatePackaging.MatrixSupport
