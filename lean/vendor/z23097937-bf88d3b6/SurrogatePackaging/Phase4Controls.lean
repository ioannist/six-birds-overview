import SurrogatePackaging.CompletionStability

namespace SurrogatePackaging.Phase4Controls
noncomputable section
open PathCompletion

/-- Three-vertex path with a costly direct edge. -/
def rawThree : Dissimilarity (Fin 3) where
  dist := ![![0,1,3],![1,0,1],![3,1,0]]
  nonnegative := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  symmetric := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  diagonal := by intro x; fin_cases x <;> norm_num

def lineThree : Dissimilarity (Fin 3) where
  dist := ![![0,1,2],![1,0,1],![2,1,0]]
  nonnegative := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  symmetric := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  diagonal := by intro x; fin_cases x <;> norm_num

def zeroEdgeThree : Dissimilarity (Fin 3) where
  dist := ![![0,0,3],![0,0,0],![3,0,0]]
  nonnegative := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  symmetric := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  diagonal := by intro x; fin_cases x <;> norm_num

theorem lineThree_triangle : TriangleLaw .additive lineThree := by
  intro x y z;fin_cases x <;> fin_cases y <;> fin_cases z <;>
    norm_num [lineThree,combine]

theorem lineThree_below_raw : ∀ x y, lineThree.dist x y ≤ rawThree.dist x y := by
  intro x y;fin_cases x <;> fin_cases y <;> norm_num [lineThree,rawThree]

theorem additive_three_value : (additive rawThree).dist 0 2 = 2 := by
  have lo := greatest .additive rawThree lineThree lineThree_triangle lineThree_below_raw 0 2
  have hi := distance_le_walk .additive rawThree (0 : Fin 3) [1,2]
  norm_num [lineThree,rawThree,finish,cost,combine] at lo
  norm_num [finish,cost,combine,rawThree] at hi
  change distance .additive rawThree 0 2 ≤ (1 : ℚ) + 1 at hi
  norm_num at hi
  exact le_antisymm hi lo

theorem additive_zero_edge_value : (additive zeroEdgeThree).dist 0 2 = 0 := by
  have hi := distance_le_walk .additive zeroEdgeThree (0 : Fin 3) [1,2]
  norm_num [zeroEdgeThree,finish,cost,combine] at hi
  exact le_antisymm hi (distance_nonnegative .additive zeroEdgeThree 0 2)

theorem input_change_one : UniformBound zeroEdgeThree rawThree 1 := by
  intro x y;fin_cases x <;> fin_cases y <;> norm_num [zeroEdgeThree,rawThree]

/-- A genuine finite sharpness witness, not a floating-point observation. -/
theorem additive_constant_two_attained :
    UniformBound zeroEdgeThree rawThree 1 ∧
    |(additive rawThree).dist 0 2 - (additive zeroEdgeThree).dist 0 2| = 2 := by
  exact ⟨input_change_one,by rw [additive_three_value,additive_zero_edge_value];norm_num⟩

theorem rawThree_not_triangle : ¬TriangleLaw .additive rawThree := by
  intro h
  have hh := h 0 1 2
  change (3 : ℚ) ≤ 1 + 1 at hh
  norm_num at hh

theorem lineThree_not_ultra : ¬TriangleLaw .bottleneck lineThree := by
  intro h
  have hh := h 0 1 2
  change (2 : ℚ) ≤ max 1 1 at hh
  norm_num at hh

end
end SurrogatePackaging.Phase4Controls
