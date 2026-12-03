import QuantitativeClosuresPaper.Enlarged.ProjectedPrediction
import QuantitativeClosuresPaper.Enlarged.Geometry
namespace QuantitativeClosuresPaper.Enlarged.FourState
noncomputable section
/-- Enumerates each sector-path weight from retained input to ending sector i.
Each predecessor sector contributes a separate list, including zero weights. -/
def pathWeights (b : ℕ → Budget) : ℕ → Fin 2 → List ℝ
  | 0,i => if i=0 then [1] else []
  | n+1,i => ((pathWeights b n 0).map (fun w => M (b n) i 0*w)) ++
                ((pathWeights b n 1).map (fun w => M (b n) i 1*w))
 theorem sum_scaled (a : ℝ) (ws : List ℝ) : (ws.map (fun w => a*w)).sum = a*ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih,mul_add]
 theorem path_sum (b : ℕ → Budget) (n : ℕ) : ∀ i,(pathWeights b n i).sum = uv b n i := by
  induction n with
  | zero => intro i; fin_cases i <;> simp [pathWeights,uv]
  | succ n ih => intro i; fin_cases i <;> simp [pathWeights,sum_scaled,ih,uv,M]
 theorem path_matrix_identity (b : ℕ → Budget) (n : ℕ) (i : Fin 2) :
    (pathWeights b n i).sum = matrixProduct b n i 0 := by rw [path_sum,matrix_column]
 theorem returned_path_readout (b : ℕ → Budget) (n : ℕ) :
    excursion b n = (pathWeights b n 0).sum - ∏ j ∈ Finset.range n,(b j).r := by
  rw [path_sum,← R_product,excursion_identity,matrix_column]
 theorem prefix_L2_optimal (b : ℕ → Budget) (n : ℕ) :
    (∀ f,L2norm (fun i => P (propagate b n (P f)) i-retainedProduct b n f i) ≤
      (matrixProduct b n 0 0-∏ j ∈ Finset.range n,(b j).r)*L2norm f) ∧
    ∃ f,coeff f 0=0 ∧ L2norm f=1 ∧
      L2norm (fun i => P (propagate b n (P f)) i-retainedProduct b n f i) =
        matrixProduct b n 0 0-∏ j ∈ Finset.range n,(b j).r :=
  exactNorm_L2 (prefix_exact_norm b n)

end
end QuantitativeClosuresPaper.Enlarged.FourState
