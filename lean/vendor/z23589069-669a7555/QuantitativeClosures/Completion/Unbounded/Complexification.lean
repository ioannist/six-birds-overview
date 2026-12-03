import Mathlib
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false

/-- Ordinary complexification of a real Hilbert space, with the Euclidean
pair norm. This is not the product sup norm. -/
def ComplexHilbert (H : Type*) := WithLp 2 (H × H)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance : NormedAddCommGroup (ComplexHilbert H) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (H × H)))
instance [CompleteSpace H] : CompleteSpace (ComplexHilbert H) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (H × H)))

abbrev realPart (v : ComplexHilbert H) : H := (WithLp.ofLp v).1
abbrev imagPart (v : ComplexHilbert H) : H := (WithLp.ofLp v).2

def complexSmul (z : ℂ) (v : ComplexHilbert H) : ComplexHilbert H :=
  WithLp.toLp 2 (z.re • realPart v-z.im • imagPart v,
    z.im • realPart v+z.re • imagPart v)
instance complexSMulInstance : SMul ℂ (ComplexHilbert H) := ⟨complexSmul⟩

@[simp] theorem realPart_smul (z : ℂ) (v : ComplexHilbert H) :
    realPart (z • v)=z.re • realPart v-z.im • imagPart v := rfl
@[simp] theorem imagPart_smul (z : ℂ) (v : ComplexHilbert H) :
    imagPart (z • v)=z.im • realPart v+z.re • imagPart v := rfl

@[simp] theorem realPart_add (v w : ComplexHilbert H) : realPart (v+w)=realPart v+realPart w := rfl
@[simp] theorem imagPart_add (v w : ComplexHilbert H) : imagPart (v+w)=imagPart v+imagPart w := rfl
@[simp] theorem realPart_mk (x y : H) : realPart (WithLp.toLp 2 (x,y) : ComplexHilbert H)=x := rfl
@[simp] theorem imagPart_mk (x y : H) : imagPart (WithLp.toLp 2 (x,y) : ComplexHilbert H)=y := rfl

theorem complexHilbert_ext {v w : ComplexHilbert H} (h1 : realPart v=realPart w) (h2 : imagPart v=imagPart w) : v=w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

instance : Module ℂ (ComplexHilbert H) := Module.ofMinimalAxioms
  (by intro z v w; apply complexHilbert_ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSMulInstance,complexSmul,smul_add] <;> try abel)
  (by intro z w v; apply complexHilbert_ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSMulInstance,complexSmul,add_smul] <;> try abel)
  (by intro z w v; apply complexHilbert_ext <;>
      simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSMulInstance,complexSmul,Complex.mul_re,Complex.mul_im,smul_add,smul_sub,add_smul,sub_smul,smul_smul] <;> module)
  (by intro v; apply complexHilbert_ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_smul,imagPart_smul,complexSMulInstance,complexSmul])

theorem complexHilbert_norm_sq (v : ComplexHilbert H) :
    ‖v‖^2=‖realPart v‖^2+‖imagPart v‖^2 := WithLp.prod_norm_sq_eq_of_L2 v

/-- Coordinate calculation proves the complex norm compatibility exactly. -/
theorem complex_smul_norm_sq (z : ℂ) (v : ComplexHilbert H) :
    ‖z • v‖^2=‖z‖^2*‖v‖^2 := by
  rw [complexHilbert_norm_sq,realPart_smul,imagPart_smul,norm_sub_sq_real,norm_add_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [Complex.sq_norm,Complex.normSq_apply,complexHilbert_norm_sq]
  ring

instance : NormedSpace ℂ (ComplexHilbert H) where
  norm_smul_le z v := le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg z) (norm_nonneg v))).mp
    (by rw [mul_pow]; exact complex_smul_norm_sq z v))

def complexInner (v w : ComplexHilbert H) : ℂ :=
  ⟨inner ℝ (realPart v) (realPart w)+inner ℝ (imagPart v) (imagPart w),
   inner ℝ (realPart v) (imagPart w)-inner ℝ (imagPart v) (realPart w)⟩
instance complexInnerInstance : Inner ℂ (ComplexHilbert H) := ⟨complexInner⟩

instance : InnerProductSpace ℂ (ComplexHilbert H) where
  norm_sq_eq_re_inner v := by
    change ‖v‖^2=inner ℝ (realPart v) (realPart v)+inner ℝ (imagPart v) (imagPart v)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,complexHilbert_norm_sq]
  conj_inner_symm v w := by
    change star (complexInner w v)=complexInner v w
    apply Complex.ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSmul,complexInnerInstance,complexInner,real_inner_comm] <;> ring
  add_left v w u := by
    change complexInner (v+w) u=complexInner v u+complexInner w u
    apply Complex.ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSmul,complexInnerInstance,complexInner,inner_add_left] <;> ring
  smul_left v w z := by
    change complexInner (complexSmul z v) w=star z*complexInner v w
    apply Complex.ext <;> simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,realPart_smul,imagPart_smul,complexSmul,complexInnerInstance,complexInner,real_inner_smul_left,inner_sub_left,inner_add_left,
      Complex.mul_re,Complex.mul_im] <;> ring

/-- Isometric inclusion of the original real Hilbert space. -/
def realEmbed (x : H) : ComplexHilbert H := WithLp.toLp 2 (x,0)

theorem realEmbed_norm (x : H) : ‖realEmbed x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [complexHilbert_norm_sq]
  simp [realEmbed]

/-- Coordinate extension is genuinely complex linear. -/
def extendLinear (T : H →L[ℝ] H) : ComplexHilbert H →ₗ[ℂ] ComplexHilbert H where
  toFun v := WithLp.toLp 2 (T (realPart v),T (imagPart v))
  map_add' v w := by
    apply complexHilbert_ext <;>
      simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_add,imagPart_add,map_add]
  map_smul' z v := by
    apply complexHilbert_ext <;>
      simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,realPart_smul,imagPart_smul,map_add,map_sub,map_smul]

theorem extendLinear_bound (T : H →L[ℝ] H) (v : ComplexHilbert H) :
    ‖extendLinear T v‖ ≤ ‖T‖*‖v‖ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (realPart v)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (imagPart v)) 2
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
  rw [complexHilbert_norm_sq,mul_pow,complexHilbert_norm_sq]
  change ‖T (realPart v)‖^2+‖T (imagPart v)‖^2 ≤ ‖T‖^2*(‖realPart v‖^2+‖imagPart v‖^2)
  nlinarith

def extendOperator (T : H →L[ℝ] H) : ComplexHilbert H →L[ℂ] ComplexHilbert H :=
  (extendLinear T).mkContinuous ‖T‖ (extendLinear_bound T)

theorem extendOperator_real (T : H →L[ℝ] H) (x : H) :
    extendOperator T (realEmbed x)=realEmbed (T x) := by
  apply complexHilbert_ext <;> simp [extendOperator,extendLinear,realEmbed]

/-- Exact norm equality, including the zero Hilbert space; no factor is lost. -/
theorem extendOperator_norm (T : H →L[ℝ] H) : ‖extendOperator T‖=‖T‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (extendLinear_bound T)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hh := (extendOperator T).le_opNorm (realEmbed x)
    rwa [extendOperator_real,realEmbed_norm,realEmbed_norm] at hh

@[simp] theorem realPart_extend (T : H →L[ℝ] H) (v : ComplexHilbert H) :
    realPart (extendOperator T v)=T (realPart v) := rfl
@[simp] theorem imagPart_extend (T : H →L[ℝ] H) (v : ComplexHilbert H) :
    imagPart (extendOperator T v)=T (imagPart v) := rfl

theorem extendOperator_injective (T : H →L[ℝ] H) (hi : Function.Injective T) :
    Function.Injective (extendOperator T) := by
  intro v w hh
  apply complexHilbert_ext
  · apply hi; simpa using congrArg realPart hh
  · apply hi; simpa using congrArg imagPart hh

/-- The actual complex adjoint identity, with the library's conjugate-linear-first convention. -/
theorem extendOperator_inner (T : H →L[ℝ] H) [CompleteSpace H] (v w : ComplexHilbert H) :
    inner ℂ (extendOperator T.adjoint v) w=inner ℂ v (extendOperator T w) := by
  have hs : ∀ x y : H, inner ℝ (T.adjoint x) y=inner ℝ x (T y) :=
    fun x y => T.adjoint_inner_left y x
  change complexInner (extendOperator T.adjoint v) w=complexInner v (extendOperator T w)
  apply Complex.ext <;>
    simp [-WithLp.ofLp_fst,-WithLp.ofLp_snd,complexInner,realPart_extend,imagPart_extend,hs]

theorem extendOperator_adjoint (T : H →L[ℝ] H) [CompleteSpace H] :
    extendOperator T.adjoint=(extendOperator T).adjoint := by
  ext v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact extendOperator_inner T v w

theorem extendOperator_selfAdjoint (T : H →L[ℝ] H) [CompleteSpace H] (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (extendOperator T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [← extendOperator_adjoint,ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]

theorem extendOperator_positive (T : H →L[ℝ] H) [CompleteSpace H] (hT : T.IsPositive) :
    (extendOperator T).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨extendOperator_selfAdjoint T hT.isSelfAdjoint,?_⟩
  intro v
  change 0 ≤ (complexInner (extendOperator T v) v).re
  change 0 ≤ inner ℝ (T (realPart v)) (realPart v)+inner ℝ (T (imagPart v)) (imagPart v)
  exact add_nonneg (hT.re_inner_nonneg_left _) (hT.re_inner_nonneg_left _)

end QuantitativeClosures.Completion.Unbounded
