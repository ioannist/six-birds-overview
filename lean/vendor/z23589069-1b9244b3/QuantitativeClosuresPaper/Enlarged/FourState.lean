import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace QuantitativeClosuresPaper.Enlarged
namespace FourState
noncomputable section
abbrev Vec := Fin 4 → ℝ
abbrev Op := Vec → Vec
def one : Vec := fun _ => 1
def x : Vec := ![1, 1, -1, -1]
def y : Vec := ![1, -1, 1, -1]
def z : Vec := ![1, -1, -1, 1]
/-- Uniform probability L² inner product, NOT a matrix entry norm. -/
def inner (f g : Vec) : ℝ := (∑ i, f i * g i) / 4
def normSq (f : Vec) : ℝ := inner f f
def coeff (f : Vec) : Vec := ![inner one f, inner x f, inner y f, inner z f]
def synth (a : Vec) : Vec := fun i => a 0 + a 1 * x i + a 2 * y i + a 3 * z i
macro "walsh" : tactic => `(tactic| (simp [inner, normSq, coeff, synth, one, x, y, z, Fin.sum_univ_succ]; ring))
theorem reconstruct (f : Vec) : synth (coeff f) = f := by
  funext i; fin_cases i <;> walsh
theorem parseval (f : Vec) : normSq f = ∑ i, (coeff f i)^2 := by walsh
theorem coeff_synth (a : Vec) : coeff (synth a) = a := by
  funext i; fin_cases i <;> walsh
theorem normSq_synth (a : Vec) : normSq (synth a) = ∑ i, (a i)^2 := by
  rw [parseval, coeff_synth]
theorem inner_synth (a b : Vec) : inner (synth a) (synth b) = ∑ i, a i * b i := by walsh
theorem x_unit : normSq x = 1 := by norm_num [normSq,inner,x,Fin.sum_univ_succ]
theorem y_unit : normSq y = 1 := by norm_num [normSq,inner,y,Fin.sum_univ_succ]
theorem z_unit : normSq z = 1 := by norm_num [normSq,inner,z,Fin.sum_univ_succ]
theorem characters_centered : inner one x = 0 ∧ inner one y = 0 ∧ inner one z = 0 := by
  norm_num [inner,one,x,y,z,Fin.sum_univ_succ]
theorem characters_orthogonal : inner x y = 0 ∧ inner x z = 0 ∧ inner y z = 0 := by
  norm_num [inner,x,y,z,Fin.sum_univ_succ]
/-- All three budgets are freely prescribed real numbers, subject only to N's restrictions. -/
structure Budget where
  r : ℝ
  s : ℝ
  e : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  he : 0 ≤ e
  hhidden : s + e ≤ 1
  hcap : r + 2*e ≤ 1
  hdet : e^2 ≤ r*s

def d (b : Budget) : ℝ := max 0 (b.r+b.s+2*b.e-1)
theorem d_nonneg (b : Budget) : 0 ≤ d b := le_max_left _ _
theorem d_le_s (b : Budget) : d b ≤ b.s := by
  apply max_le b.hs; linarith [b.hcap]
theorem r_le_one (b : Budget) : b.r ≤ 1 := by linarith [b.hcap,b.he]
theorem zero_boundary (b : Budget) (h : b.r = 0) : b.e = 0 := by
  have hd := b.hdet
  rw [h,zero_mul] at hd
  nlinarith [sq_nonneg b.e,b.he]
theorem entry_upper_bounds (b : Budget) : d b ≤ 1+b.r-b.s ∧ d b ≤ 1-b.r+b.s := by
  constructor
  · apply max_le
    · linarith [b.hhidden,b.he,b.hr]
    · linarith [b.hhidden]
  · apply max_le
    · linarith [r_le_one b,b.hs]
    · linarith [b.hcap,b.he]
def kernel (b : Budget) (i j : Fin 4) : ℝ :=
  (1 + b.r*x i*x j + b.s*y i*y j + b.e*(x i*y j+y i*x j) + d b*z i*z j)/4
def applyKernel (b : Budget) (f : Vec) : Vec := fun i => ∑ j, kernel b i j * f j
theorem applyKernel_add (b : Budget) (f g : Vec) :
    applyKernel b (f+g) = applyKernel b f+applyKernel b g := by
  funext i; simp [applyKernel,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem applyKernel_scale (b : Budget) (a : ℝ) (f : Vec) :
    applyKernel b (a • f) = a • applyKernel b f := by
  funext i; simp [applyKernel,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
/-- Algebraic linear operator; no default Pi/matrix norm is invoked. -/
def linearKernel (b : Budget) : Vec →ₗ[ℝ] Vec where
  toFun := applyKernel b
  map_add' := applyKernel_add b
  map_smul' := applyKernel_scale b
theorem entry_nonneg (b : Budget) (i j : Fin 4) : 0 ≤ kernel b i j := by
  have hd := d_nonneg b
  have hds := d_le_s b
  have hr1 := r_le_one b
  have hdl : b.r+b.s+2*b.e-1 ≤ d b := le_max_right _ _
  have hr := b.hr; have hs := b.hs; have he := b.he; have hu := entry_upper_bounds b; have hc := b.hcap
  fin_cases i <;> fin_cases j <;> simp [kernel,x,y,z] <;> linarith
 theorem row_sum (b : Budget) (i : Fin 4) : ∑ j, kernel b i j = 1 := by
  fin_cases i <;> simp [kernel,x,y,z,Fin.sum_univ_succ] <;> ring
 theorem symmetric (b : Budget) (i j : Fin 4) : kernel b i j = kernel b j i := by
  unfold kernel; ring
 theorem uniform_invariant (b : Budget) (j : Fin 4) : ∑ i, (1/4:ℝ)*kernel b i j = 1/4 := by
  simp_rw [symmetric b _ j]; rw [← Finset.mul_sum, row_sum]; ring
 theorem detailed_balance (b : Budget) (i j : Fin 4) :
    (1/4:ℝ)*kernel b i j = (1/4:ℝ)*kernel b j i := by rw [symmetric]
 theorem action (b : Budget) (a : Vec) : applyKernel b (synth a) =
    synth ![a 0, b.r*a 1+b.e*a 2, b.e*a 1+b.s*a 2, d b*a 3] := by
  funext i; fin_cases i <;> simp [applyKernel,kernel,synth,x,y,z,Fin.sum_univ_succ] <;> ring
 theorem action_coeff (b : Budget) (f : Vec) : coeff (applyKernel b f) =
    ![coeff f 0, b.r*coeff f 1+b.e*coeff f 2,
      b.e*coeff f 1+b.s*coeff f 2, d b*coeff f 3] := by
  conv_lhs => rw [← reconstruct f]
  rw [action, coeff_synth]
 theorem quadratic_nonneg (b : Budget) (a c : ℝ) :
    0 ≤ b.r*a^2+2*b.e*a*c+b.s*c^2 := by
  by_cases h : b.r = 0
  · have he := zero_boundary b h; simp only [h,he,zero_mul,mul_zero,zero_add]; exact mul_nonneg b.hs (sq_nonneg c)
  · have hr : 0 < b.r := lt_of_le_of_ne b.hr (Ne.symm h)
    have ht : 0 ≤ (b.r*b.s-b.e^2)*c^2 := mul_nonneg (sub_nonneg.mpr b.hdet) (sq_nonneg c)
    have hi : b.r*(b.r*a^2+2*b.e*a*c+b.s*c^2) = (b.r*a+b.e*c)^2+(b.r*b.s-b.e^2)*c^2 := by ring
    have hp : 0 ≤ b.r*(b.r*a^2+2*b.e*a*c+b.s*c^2) := by rw [hi]; positivity
    exact nonneg_of_mul_nonneg_right hp hr
 theorem psd (b : Budget) (f : Vec) : 0 ≤ inner f (applyKernel b f) := by
  have h := quadratic_nonneg b (coeff f 1) (coeff f 2)
  have hz := mul_nonneg (d_nonneg b) (sq_nonneg (coeff f 3))
  conv_rhs => rw [← reconstruct f]
  rw [action,inner_synth]
  simp [Fin.sum_univ_succ]; nlinarith [sq_nonneg (coeff f 0)]
/-- The lens q=x is structural and independent of budgets. -/
def q : Fin 4 → ℝ := x
def P (f : Vec) : Vec := synth ![0, coeff f 1, 0, 0]
def Q (f : Vec) : Vec := synth ![0, 0, coeff f 2, coeff f 3]
def lensExpectation (f : Vec) : Vec := synth ![coeff f 0, coeff f 1, 0, 0]
theorem lens_fiber_average (f : Vec) : lensExpectation f =
    ![(f 0+f 1)/2,(f 0+f 1)/2,(f 2+f 3)/2,(f 2+f 3)/2] := by
  funext i; fin_cases i <;> simp [lensExpectation] <;> walsh
 theorem P_idempotent (f : Vec) : P (P f) = P f := by simp [P,coeff_synth]
 theorem centered_split (f : Vec) (h : coeff f 0 = 0) :
    (fun i => P f i+Q f i) = f := by
  rw [← reconstruct f]; funext i
  simp [P,Q,coeff_synth,synth,h]; ring
/-- An exact uniform L² norm certificate: universal square bound and unit attainment.
The centered block maps vanish on constants; the ambient bound is stronger.
Square-root monotonicity gives the actual uniform/Euclidean L² operator norm. -/
def ExactNorm (T : Op) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ f, normSq (T f) ≤ r^2*normSq f) ∧
  ∃ f, coeff f 0 = 0 ∧ normSq f = 1 ∧ normSq (T f) = r^2
 theorem coefficient_bound (f : Vec) (i : Fin 4) : (coeff f i)^2 ≤ normSq f := by
  rw [parseval]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
 theorem rank_one_norm (a : ℝ) (ha : 0 ≤ a) :
    ExactNorm (fun f => synth ![0,a*coeff f 1,0,0]) a := by
  refine ⟨ha, ?_, x, ?_, x_unit, ?_⟩
  · intro f; rw [normSq_synth]; simp [Fin.sum_univ_succ]
    nlinarith [mul_le_mul_of_nonneg_left (coefficient_bound f 1) (sq_nonneg a)]
  · norm_num [coeff,inner,one,x,Fin.sum_univ_succ]
  · norm_num [coeff,inner,one,x,Fin.sum_univ_succ,normSq_synth]
 theorem retained_formula (b : Budget) (f : Vec) : P (applyKernel b (P f)) =
    synth ![0,b.r*coeff f 1,0,0] := by simp [P,action,coeff_synth]
 theorem retained_norm (b : Budget) : ExactNorm (fun f => P (applyKernel b (P f))) b.r := by
  simp_rw [retained_formula]; exact rank_one_norm b.r b.hr
 theorem hidden_formula (b : Budget) (f : Vec) : Q (applyKernel b (Q f)) =
    synth ![0,0,b.s*coeff f 2,d b*coeff f 3] := by simp [Q,action,coeff_synth]
 theorem hidden_norm (b : Budget) : ExactNorm (fun f => Q (applyKernel b (Q f))) b.s := by
  simp_rw [hidden_formula]; refine ⟨b.hs, ?_, y, ?_, y_unit, ?_⟩
  · intro f; rw [normSq_synth,parseval]; simp [Fin.sum_univ_succ]
    have hds : (d b)^2 ≤ b.s^2 := by nlinarith [d_nonneg b,d_le_s b,b.hs]
    have hm := mul_le_mul_of_nonneg_right hds (sq_nonneg (coeff f 3))
    nlinarith [mul_nonneg (sq_nonneg b.s) (sq_nonneg (coeff f 0)),
      mul_nonneg (sq_nonneg b.s) (sq_nonneg (coeff f 1))]
  · norm_num [coeff,inner,one,y,Fin.sum_univ_succ]
  · norm_num [normSq_synth,coeff,inner,x,y,z,one,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
 theorem leakage_formula (b : Budget) (f : Vec) : P (applyKernel b (Q f)) =
    synth ![0,b.e*coeff f 2,0,0] := by simp [P,Q,action,coeff_synth]
 theorem leakage_norm (b : Budget) : ExactNorm (fun f => P (applyKernel b (Q f))) b.e := by
  simp_rw [leakage_formula]; refine ⟨b.he, ?_, y, ?_, y_unit, ?_⟩
  · intro f; rw [normSq_synth]; simp [Fin.sum_univ_succ]
    nlinarith [mul_le_mul_of_nonneg_left (coefficient_bound f 2) (sq_nonneg b.e)]
  · norm_num [coeff,inner,one,y,Fin.sum_univ_succ]
  · norm_num [normSq_synth,coeff,inner,x,y,z,one,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
end
end FourState
end QuantitativeClosuresPaper.Enlarged
