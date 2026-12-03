import SurrogatePackaging.CompletionStability

namespace SurrogatePackaging.PathCompletion
set_option maxHeartbeats 2000000
noncomputable section

/-- The ordinary line metric on `Fin n`. -/
def sharpLine (n : ℕ) : Dissimilarity (Fin n) where
  dist i j := |(i.val : ℚ) - j.val|
  nonnegative i j := abs_nonneg _
  symmetric i j := by rw [abs_sub_comm]
  diagonal i := by simp

/-- Decrease each line distance by one, with a floor at zero. -/
def sharpCut (n : ℕ) : Dissimilarity (Fin n) where
  dist i j := max ((sharpLine n).dist i j - 1) 0
  nonnegative i j := le_max_right _ _
  symmetric i j := by rw [(sharpLine n).symmetric i j]
  diagonal i := by simp [sharpLine]
theorem sharpLine_triangle (n : ℕ) : TriangleLaw .additive (sharpLine n) := by
  intro x y z
  change |(x.val : ℚ) - z.val| ≤ |(x.val : ℚ) - y.val| + |(y.val : ℚ) - z.val|
  exact abs_sub_le _ _ _
theorem sharp_input_bound (n : ℕ) : UniformBound (sharpLine n) (sharpCut n) 1 := by
  intro x y
  dsimp [sharpLine,sharpCut]
  have hd : 0 ≤ |(x.val : ℚ) - y.val| := abs_nonneg _
  have h1 : |(x.val : ℚ) - y.val| - 1 ≤ max (|(x.val : ℚ) - y.val| - 1) 0 := le_max_left _ _
  have h0 : 0 ≤ max (|(x.val : ℚ) - y.val| - 1) 0 := le_max_right _ _
  have hu : max (|(x.val : ℚ) - y.val| - 1) 0 ≤ |(x.val : ℚ) - y.val| := max_le (by linarith) hd
  rw [abs_le]
  constructor <;> linarith
theorem sharpCut_adj (n : ℕ) (j : Fin n) (hj : j.val + 1 < n) :
    (sharpCut n).dist j ⟨j.val + 1,hj⟩ = 0 := by
  simp [sharpCut,sharpLine]
theorem sharpCut_zero (n : ℕ) [NeZero n] (y : Fin n) :
    distance .additive (sharpCut n) 0 y = 0 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    induction y using Fin.induction with
    | zero => exact distance_diagonal .additive (sharpCut (m+1)) 0
    | succ j ih =>
      have hj : j.val + 1 < m+1 := by omega
      have hs : distance .additive (sharpCut (m+1)) j.castSucc j.succ = 0 := by
        have h := distance_le_input .additive (sharpCut (m+1)) j.castSucc j.succ
        have hz : (sharpCut (m+1)).dist j.castSucc j.succ = 0 := by
          convert sharpCut_adj (m+1) j.castSucc hj using 1
        rw [hz] at h
        exact le_antisymm h (distance_nonnegative .additive (sharpCut (m+1)) j.castSucc j.succ)
      have ht := distance_triangle .additive (sharpCut (m+1)) (0 : Fin (m+1)) j.castSucc j.succ
      simp only [combine, ih, hs, add_zero] at ht
      exact le_antisymm ht (distance_nonnegative .additive (sharpCut (m+1)) 0 j.succ)
theorem sharpLine_end (n : ℕ) (hn : 2 ≤ n) :
    (sharpLine n).dist ⟨0, by omega⟩ ⟨n-1, by omega⟩ = (n-1 : ℕ) := by
  simp [sharpLine]
theorem sharpCut_end (n : ℕ) (hn : 2 ≤ n) :
    (additive (sharpCut n)).dist ⟨0, by omega⟩ ⟨n-1, by omega⟩ = 0 := by
  letI : NeZero n := ⟨by omega⟩
  exact sharpCut_zero n ⟨n-1, by omega⟩
theorem additive_all_n_sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ d e : Dissimilarity (Fin n), UniformBound d e 1 ∧
      tableSup (additive d) (additive e) = (n-1 : ℕ) := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨sharpLine n, sharpCut n, sharp_input_bound n, ?_⟩
  let y : Fin n := ⟨n-1, by omega⟩
  have hu := (SPT_T6_quantitative_completions (sharpLine n) (sharpCut n) (by norm_num) (sharp_input_bound n)).2
  have he := (tableSup_bound (additive (sharpLine n)) (additive (sharpCut n))) (0 : Fin n) y
  have hl : (additive (sharpLine n)).dist 0 y = (n-1 : ℕ) := by
    change (completion .additive (sharpLine n)).dist 0 y = _
    rw [recovers .additive (sharpLine n) (sharpLine_triangle n)]
    simpa [y] using sharpLine_end n hn
  have hz : (additive (sharpCut n)).dist 0 y = 0 := by
    simpa [y] using sharpCut_end n hn
  rw [hl,hz] at he
  have hnon : (0 : ℚ) ≤ (n-1 : ℕ) := Nat.cast_nonneg _
  rw [sub_zero,abs_of_nonneg hnon] at he
  have hu' : tableSup (additive (sharpLine n)) (additive (sharpCut n)) ≤ (n-1 : ℕ) := by
    simpa using hu
  exact le_antisymm hu' he

#print axioms sharpLine_triangle
#print axioms sharp_input_bound
#print axioms sharpCut_adj
#print axioms sharpCut_zero
#print axioms sharpLine_end
#print axioms sharpCut_end
#print axioms additive_all_n_sharp

end
end SurrogatePackaging.PathCompletion
