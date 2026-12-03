import SurrogatePackaging.BottleneckCompletion

namespace SurrogatePackaging.PathCompletion
noncomputable section
variable {X : Type} [Fintype X]

def UniformBound (d e : Dissimilarity X) (k : ℚ) : Prop :=
  ∀ x y, |d.dist x y - e.dist x y| ≤ k

theorem sum_cost_perturb (d e : Dissimilarity X) {k : ℚ}
    (h : UniformBound d e k) (x : X) (l : List X) :
    cost .additive d x l ≤ cost .additive e x l + (l.length : ℚ)*k := by
  induction l generalizing x with
  | nil => simp [cost]
  | cons y l ih =>
    have he := (abs_le.mp (h x y)).2
    have ht := ih y
    simp only [cost_cons,combine,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem max_cost_perturb (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) (x : X) (l : List X) :
    cost .bottleneck d x l ≤ cost .bottleneck e x l + k := by
  induction l generalizing x with
  | nil => simpa [cost] using hk
  | cons y l ih =>
    have he := (abs_le.mp (h x y)).2
    have ht := ih y
    change max (d.dist x y) (cost .bottleneck d y l) ≤
      max (e.dist x y) (cost .bottleneck e y l) + k
    apply max_le
    · have hm := le_max_left (e.dist x y) (cost .bottleneck e y l); linarith
    · have hm := le_max_right (e.dist x y) (cost .bottleneck e y l); linarith

theorem uniformBound_symm (d e : Dissimilarity X) {k : ℚ} (h : UniformBound d e k) :
    UniformBound e d k := by
  intro x y; simpa only [abs_sub_comm] using h x y

theorem additive_perturbation_one_way (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) (x y : X) :
    (additive d).dist x y ≤ (additive e).dist x y + ((Fintype.card X - 1 : ℕ) : ℚ)*k := by
  obtain ⟨p,hp⟩ := distance_attained .additive e x y
  have h0 := distance_le_route .additive d p
  have h1 := sum_cost_perturb d e h x p.val.val
  have hlen : (p.val.val.length : ℚ) ≤ ((Fintype.card X - 1 : ℕ) : ℚ) := by
    exact_mod_cast route_length_bound p
  have hmul := mul_le_mul_of_nonneg_right hlen hk
  change distance .additive d x y ≤ distance .additive e x y + _
  rw [hp] at h1
  linarith

theorem bottleneck_perturbation_one_way (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) (x y : X) :
    (bottleneck d).dist x y ≤ (bottleneck e).dist x y + k := by
  obtain ⟨p,hp⟩ := distance_attained .bottleneck e x y
  have h0 := distance_le_route .bottleneck d p
  have h1 := max_cost_perturb d e hk h x p.val.val
  rw [hp] at h1
  exact le_trans h0 h1

theorem additive_perturbation (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) (x y : X) :
    |(additive d).dist x y - (additive e).dist x y| ≤
      ((Fintype.card X - 1 : ℕ) : ℚ)*k := by
  have a := additive_perturbation_one_way d e hk h x y
  have b := additive_perturbation_one_way e d hk (uniformBound_symm d e h) x y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bottleneck_perturbation (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) (x y : X) :
    |(bottleneck d).dist x y - (bottleneck e).dist x y| ≤ k := by
  have a := bottleneck_perturbation_one_way d e hk h x y
  have b := bottleneck_perturbation_one_way e d hk (uniformBound_symm d e h) x y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Sup-norm of an empty or singleton table is zero. A default 0 makes
empty-carrier handling explicit without manufacturing a vertex. -/
def tableSup (d e : Dissimilarity X) : ℚ :=
  let values := insert 0 (Finset.univ.image (fun p : X × X => |d.dist p.1 p.2-e.dist p.1 p.2|))
  values.max' (Finset.insert_nonempty _ _)

theorem tableSup_nonnegative (d e : Dissimilarity X) : 0 ≤ tableSup d e := by
  apply Finset.le_max'; exact Finset.mem_insert_self _ _

theorem tableSup_bound (d e : Dissimilarity X) : UniformBound d e (tableSup d e) := by
  intro x y
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩)

theorem tableSup_le (d e : Dissimilarity X) {k : ℚ} (hk : 0 ≤ k)
    (h : UniformBound d e k) : tableSup d e ≤ k := by
  apply Finset.max'_le
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hk
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv; exact h p.1 p.2

/-- Empty and singleton carriers have exact zero table discrepancy. -/
theorem tableSup_subsingleton [Subsingleton X] (d e : Dissimilarity X) :
    tableSup d e = 0 := by
  apply le_antisymm (tableSup_le d e le_rfl ?_) (tableSup_nonnegative d e)
  intro x y
  have h : x = y := Subsingleton.elim _ _
  subst y
  simp [d.diagonal,e.diagonal]

theorem SPT_T6_quantitative_completions (d e : Dissimilarity X) {k : ℚ}
    (hk : 0 ≤ k) (h : UniformBound d e k) :
    tableSup (bottleneck d) (bottleneck e) ≤ k ∧
    tableSup (additive d) (additive e) ≤ ((Fintype.card X - 1 : ℕ) : ℚ)*k := by
  constructor
  · exact tableSup_le _ _ hk (bottleneck_perturbation d e hk h)
  · exact tableSup_le _ _ (mul_nonneg (Nat.cast_nonneg _) hk) (additive_perturbation d e hk h)
end
end SurrogatePackaging.PathCompletion
