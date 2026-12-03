import QuantitativeClosuresPaper.Enlarged.FourState
import Mathlib.Data.Matrix.Mul
namespace QuantitativeClosuresPaper.Enlarged
namespace FourState
noncomputable section
/-- The n-th kernel acts after the first n kernels. No commutation premise. -/
def propagate (b : ℕ → Budget) : ℕ → Op
  | 0 => id
  | n+1 => fun f => applyKernel (b n) (propagate b n f)
def retainedProduct (b : ℕ → Budget) : ℕ → Op
  | 0 => P
  | n+1 => fun f => P (applyKernel (b n) (retainedProduct b n f))
def uv (b : ℕ → Budget) : ℕ → (Fin 2 → ℝ)
  | 0 => ![1,0]
  | n+1 => ![(b n).r * uv b n 0 + (b n).e * uv b n 1,
               (b n).e * uv b n 0 + (b n).s * uv b n 1]
def R (b : ℕ → Budget) : ℕ → ℝ
  | 0 => 1
  | n+1 => (b n).r * R b n
def M (b : Budget) : Matrix (Fin 2) (Fin 2) ℝ := !![b.r,b.e;b.e,b.s]
def matrixProduct (b : ℕ → Budget) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n+1 => M (b n) * matrixProduct b n
 theorem matrix_column (b : ℕ → Budget) (n : ℕ) :
    ∀ i, matrixProduct b n i 0 = uv b n i := by
  induction n with
  | zero => intro i; fin_cases i <;> norm_num [matrixProduct,uv,Matrix.one_apply]
  | succ n ih => intro i; fin_cases i <;>
      simp [matrixProduct,uv,Matrix.mul_apply,Fin.sum_univ_succ,M,ih]
 theorem R_product (b : ℕ → Budget) (n : ℕ) : R b n = ∏ j ∈ Finset.range n, (b j).r := by
  induction n with
  | zero => simp [R]
  | succ n ih => simp [R,Finset.prod_range_succ,ih,mul_comm]
 theorem uv_nonneg (b : ℕ → Budget) (n : ℕ) : 0 ≤ uv b n 0 ∧ 0 ≤ uv b n 1 := by
  induction n with
  | zero => simp [uv]
  | succ n ih => simp only [uv,Matrix.cons_val_zero,Matrix.cons_val_one]
                 exact ⟨add_nonneg (mul_nonneg (b n).hr ih.1) (mul_nonneg (b n).he ih.2),
                   add_nonneg (mul_nonneg (b n).he ih.1) (mul_nonneg (b n).hs ih.2)⟩
 theorem envelope_nonneg (b : ℕ → Budget) (n : ℕ) : 0 ≤ uv b n 0 - R b n := by
  induction n with
  | zero => simp [uv,R]
  | succ n ih =>
    have hm := mul_nonneg (b n).hr ih
    have he := mul_nonneg (b n).he (uv_nonneg b n).2
    simp only [uv,R,Matrix.cons_val_zero]; nlinarith
/-- Scalar sum of excursions: old returned excursions are multiplied by r;
new returns contribute ε*v, where v sums all paths ending hidden. -/
def excursion (b : ℕ → Budget) : ℕ → ℝ
  | 0 => 0
  | n+1 => (b n).r * excursion b n + (b n).e * uv b n 1
 theorem excursion_identity (b : ℕ → Budget) (n : ℕ) :
    excursion b n = matrixProduct b n 0 0 - R b n := by
  rw [matrix_column]; induction n with
  | zero => simp [excursion,uv,R]
  | succ n ih => simp only [excursion,uv,R,Matrix.cons_val_zero]; rw [ih]; ring
 theorem propagation_span (b : ℕ → Budget) (n : ℕ) (a : ℝ) :
    propagate b n (synth ![0,a,0,0]) =
      synth ![0,a*uv b n 0,a*uv b n 1,0] := by
  induction n with
  | zero => simp [propagate,uv]
  | succ n ih => simp only [propagate]; rw [ih,action]
                 congr 1; funext i; fin_cases i <;> simp [uv] <;> ring
 theorem retained_product_formula (b : ℕ → Budget) (n : ℕ) (f : Vec) :
    retainedProduct b n f = synth ![0,R b n*coeff f 1,0,0] := by
  induction n with
  | zero => simp [retainedProduct,R,P]
  | succ n ih => simp only [retainedProduct]; rw [ih,action]; simp [P,coeff_synth,R,mul_assoc]
 theorem prefix_difference (b : ℕ → Budget) (n : ℕ) (f : Vec) :
    (fun i => P (propagate b n (P f)) i - retainedProduct b n f i) =
      synth ![0,(uv b n 0-R b n)*coeff f 1,0,0] := by
  rw [retained_product_formula]; unfold P
  rw [propagation_span]; simp only [coeff_synth]
  funext i; dsimp [synth]; ring
 theorem prefix_exact_norm (b : ℕ → Budget) (n : ℕ) :
    ExactNorm (fun f i => P (propagate b n (P f)) i - retainedProduct b n f i)
      (matrixProduct b n 0 0 - ∏ j ∈ Finset.range n, (b j).r) := by
  have hop : (fun f i => P (propagate b n (P f)) i - retainedProduct b n f i) =
      (fun f => synth ![0,(uv b n 0-R b n)*coeff f 1,0,0]) :=
    funext (prefix_difference b n)
  rw [hop,matrix_column,← R_product]
  exact rank_one_norm _ (envelope_nonneg b n)
/-- Any proposed smaller universal square-norm budget already fails on x.
The universal Hilbert block inequality is separately written; this is the
constructive lower/attainment half, for every arbitrary-changing prefix. -/
 theorem no_smaller_readout (b : ℕ → Budget) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (bound : ∀ f, normSq (fun i => P (propagate b n (P f)) i-retainedProduct b n f i)
      ≤ t^2 * normSq f) : matrixProduct b n 0 0 - R b n ≤ t := by
  have cert := prefix_exact_norm b n
  rw [← R_product] at cert
  obtain ⟨_,_,f,_,hu,he⟩ := cert
  have hf := bound f; rw [hu,he] at hf
  have hn : 0 ≤ matrixProduct b n 0 0 - R b n := by rw [matrix_column]; exact envelope_nonneg b n
  nlinarith
end
end FourState
end QuantitativeClosuresPaper.Enlarged
