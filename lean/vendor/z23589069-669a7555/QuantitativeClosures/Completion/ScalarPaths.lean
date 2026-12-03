import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace QuantitativeClosures.Completion
noncomputable section

/-- Only nonnegativity is required: there is no stochastic cap or determinant condition. -/
structure Rates where
  r : ℝ
  s : ℝ
  e : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  he : 0 ≤ e

def comparison (b : Rates) : Matrix (Fin 2) (Fin 2) ℝ := !![b.r,b.e;b.e,b.s]
def column (b : ℕ → Rates) : ℕ → (Fin 2 → ℝ)
  | 0 => ![1,0]
  | n+1 => ![(b n).r * column b n 0 + (b n).e * column b n 1,
              (b n).e * column b n 0 + (b n).s * column b n 1]
def retainedScalar (b : ℕ → Rates) : ℕ → ℝ
  | 0 => 1
  | n+1 => (b n).r * retainedScalar b n
def comparisonProduct (b : ℕ → Rates) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n+1 => comparison (b n) * comparisonProduct b n

theorem product_column (b : ℕ → Rates) (n : ℕ) :
    ∀ i, comparisonProduct b n i 0 = column b n i := by
  induction n with
  | zero => intro i; fin_cases i <;> norm_num [comparisonProduct,column,Matrix.one_apply]
  | succ n ih => intro i; fin_cases i <;>
      simp [comparisonProduct,column,Matrix.mul_apply,Fin.sum_univ_succ,comparison,ih]

theorem retainedScalar_product (b : ℕ → Rates) (n : ℕ) :
    retainedScalar b n = ∏ j ∈ Finset.range n, (b j).r := by
  induction n with
  | zero => simp [retainedScalar]
  | succ n ih => simp [retainedScalar,Finset.prod_range_succ,ih,mul_comm]

theorem column_nonneg (b : ℕ → Rates) (n : ℕ) :
    0 ≤ column b n 0 ∧ 0 ≤ column b n 1 := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    simp only [column,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨add_nonneg (mul_nonneg (b n).hr ih.1) (mul_nonneg (b n).he ih.2),
      add_nonneg (mul_nonneg (b n).he ih.1) (mul_nonneg (b n).hs ih.2)⟩

theorem retainedScalar_nonneg (b : ℕ → Rates) (n : ℕ) : 0 ≤ retainedScalar b n := by
  induction n with
  | zero => simp [retainedScalar]
  | succ n ih => exact mul_nonneg (b n).hr ih

def excursion (b : ℕ → Rates) : ℕ → ℝ
  | 0 => 0
  | n+1 => (b n).r * excursion b n + (b n).e * column b n 1

theorem excursion_nonneg (b : ℕ → Rates) (n : ℕ) : 0 ≤ excursion b n := by
  induction n with
  | zero => simp [excursion]
  | succ n ih =>
    exact add_nonneg (mul_nonneg (b n).hr ih)
      (mul_nonneg (b n).he (column_nonneg b n).2)

theorem excursion_eq (b : ℕ → Rates) (n : ℕ) :
    excursion b n = column b n 0 - retainedScalar b n := by
  induction n with
  | zero => simp [excursion,column,retainedScalar]
  | succ n ih => simp only [excursion,column,retainedScalar,Matrix.cons_val_zero]; rw [ih]; ring

def pathWeights (b : ℕ → Rates) : ℕ → Fin 2 → List ℝ
  | 0,i => if i=0 then [1] else []
  | n+1,i => ((pathWeights b n 0).map (fun w => comparison (b n) i 0*w)) ++
                ((pathWeights b n 1).map (fun w => comparison (b n) i 1*w))

theorem sum_scaled (a : ℝ) (ws : List ℝ) :
    (ws.map (fun w => a*w)).sum = a*ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih,mul_add]

theorem path_sum (b : ℕ → Rates) (n : ℕ) : ∀ i,
    (pathWeights b n i).sum = column b n i := by
  induction n with
  | zero => intro i; fin_cases i <;> simp [pathWeights,column]
  | succ n ih => intro i; fin_cases i <;> simp [pathWeights,sum_scaled,ih,column,comparison]

theorem path_matrix_identity (b : ℕ → Rates) (n : ℕ) (i : Fin 2) :
    (pathWeights b n i).sum = comparisonProduct b n i 0 := by
  rw [path_sum,product_column]

theorem returned_path_readout (b : ℕ → Rates) (n : ℕ) :
    excursion b n = (pathWeights b n 0).sum - ∏ j ∈ Finset.range n,(b j).r := by
  rw [path_sum,← retainedScalar_product,excursion_eq]

/-- Returned paths: already returned words are extended in P, and hidden-ending
words acquire their final return transition. This excludes the all-retained word. -/
def excursionWeights (b : ℕ → Rates) : ℕ → List ℝ
  | 0 => []
  | n+1 => ((excursionWeights b n).map (fun w => (b n).r*w)) ++
      ((pathWeights b n 1).map (fun w => (b n).e*w))

theorem excursionWeights_sum (b : ℕ → Rates) (n : ℕ) :
    (excursionWeights b n).sum = excursion b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [excursionWeights,sum_scaled,ih,path_sum,excursion]

theorem pathWeights_nonneg (b : ℕ → Rates) (n : ℕ) :
    ∀ i w, w ∈ pathWeights b n i → 0 ≤ w := by
  induction n with
  | zero => intro i w hw; by_cases hi : i=0 <;> simp [pathWeights,hi] at hw; subst w; norm_num
  | succ n ih =>
    intro i w hw
    simp only [pathWeights,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · apply mul_nonneg _ (ih 0 v hv)
      fin_cases i <;> simp [comparison,(b n).hr,(b n).he]
    · apply mul_nonneg _ (ih 1 v hv)
      fin_cases i <;> simp [comparison,(b n).he,(b n).hs]

theorem excursionWeights_nonneg (b : ℕ → Rates) (n : ℕ) :
    ∀ w, w ∈ excursionWeights b n → 0 ≤ w := by
  induction n with
  | zero => simp [excursionWeights]
  | succ n ih =>
    intro w hw
    simp only [excursionWeights,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · exact mul_nonneg (b n).hr (ih v hv)
    · exact mul_nonneg (b n).he (pathWeights_nonneg b n 1 v hv)

theorem returned_excursion_sum (b : ℕ → Rates) (n : ℕ) :
    comparisonProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r =
      (excursionWeights b n).sum := by
  rw [excursionWeights_sum,product_column,← retainedScalar_product,excursion_eq]

end
end QuantitativeClosures.Completion
