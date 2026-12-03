import SurrogatePackaging.ProductFiltration

namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Least ordinary hop length for a reached component pair. For an unreachable
pair the value 0 is a sentinel, NOT an asserted zero distance. Every metric use
below carries the componentRelation gate. -/
def internalHop (T : Tolerance X) (x y : X) : ℕ :=
  if h : ∃ n, Steps T.r n x y then Nat.find h else 0

theorem internalHop_spec (T : Tolerance X) {x y : X}
    (h : componentRelation T x y) : Steps T.r (internalHop T x y) x y := by
  have hh := (componentRelation_iff_steps T x y).mp h
  simp only [internalHop, dif_pos hh]
  exact Nat.find_spec hh

theorem internalHop_le (T : Tolerance X) {x y : X} {n : ℕ}
    (h : Steps T.r n x y) : internalHop T x y ≤ n := by
  have hh : ∃ k, Steps T.r k x y := ⟨n,h⟩
  simp only [internalHop, dif_pos hh]
  exact Nat.find_min' hh h

theorem steps_iff_hop (T : Tolerance X) (x y : X) (k : ℕ) :
    Steps T.r k x y ↔ componentRelation T x y ∧ internalHop T x y ≤ k := by
  constructor
  · intro h
    exact ⟨(componentRelation_iff_steps T x y).mpr ⟨k,h⟩, internalHop_le T h⟩
  · rintro ⟨hc,hk⟩
    exact Steps.monotone_length hk (internalHop_spec T hc)

/-- Maximum of finite within-component diameters; unreachable pairs contribute 0. -/
def componentDiameter (T : Tolerance X) : ℕ :=
  Finset.univ.sup (fun p : X × X => internalHop T p.1 p.2)

theorem internalHop_le_diameter (T : Tolerance X) (x y : X) :
    internalHop T x y ≤ componentDiameter T :=
  Finset.le_sup (f := fun p : X × X => internalHop T p.1 p.2)
    (Finset.mem_univ (x,y))

theorem diameter_le_iff (T : Tolerance X) (k : ℕ) :
    componentDiameter T ≤ k ↔
    ∀ x y, componentRelation T x y → Steps T.r k x y := by
  constructor
  · intro h x y hc
    exact Steps.monotone_length
      (le_trans (internalHop_le_diameter T x y) h) (internalHop_spec T hc)
  · intro h
    apply Finset.sup_le
    intro p hp
    by_cases hc : componentRelation T p.1 p.2
    · exact internalHop_le T (h p.1 p.2 hc)
    · have hn : ¬∃ n, Steps T.r n p.1 p.2 := by
        intro hh; exact hc ((componentRelation_iff_steps T p.1 p.2).mpr hh)
      simp [internalHop, hn]

theorem positive_saturation_iff (T : Tolerance X) (k : ℕ) (hk : 0 < k) :
    productLength T k = (componentAlgebra T).toSubmodule ↔ componentDiameter T ≤ k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [productLength_positive]
  change support (Steps T.r (n+1)) = support (componentRelation T) ↔ _
  constructor
  · intro h
    have hr := support_injective h
    apply (diameter_le_iff T _).mpr
    intro x y hc
    simpa only [hr] using hc
  · intro h
    congr 1; funext x y; apply propext
    constructor
    · intro hp; exact (componentRelation_iff_steps T x y).mpr ⟨n+1,hp⟩
    · exact (diameter_le_iff T _).mp h x y

/-- Empty-carrier convention is explicitly 0; positive convention otherwise. -/
def propagation (T : Tolerance X) : ℕ :=
  if Fintype.card X = 0 then 0 else max 1 (componentDiameter T)

theorem propagation_nonempty (T : Tolerance X) [Nonempty X] :
    propagation T = max 1 (componentDiameter T) := by
  simp [propagation, Fintype.card_ne_zero]

theorem propagation_empty (T : Tolerance X) [IsEmpty X] : propagation T = 0 := by
  simp [propagation]

theorem propagation_isLeast (T : Tolerance X) [Nonempty X] :
    IsLeast {k : ℕ | 0 < k ∧ productLength T k = (componentAlgebra T).toSubmodule}
      (propagation T) := by
  rw [propagation_nonempty]
  have hpos : 0 < max 1 (componentDiameter T) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  constructor
  · exact ⟨hpos,(positive_saturation_iff T _ hpos).mpr (le_max_right _ _)⟩
  · intro k hk
    exact max_le (Nat.succ_le_iff.mpr hk.1)
      ((positive_saturation_iff T k hk.1).mp hk.2)

theorem propagation_one_iff (T : Tolerance X) [Nonempty X] :
    propagation T = 1 ↔ Transitive T.r := by
  constructor
  · intro h
    have he := (propagation_isLeast T).1.2
    rw [h] at he
    change support T.r = (componentAlgebra T).toSubmodule at he
    apply (multiplicationClosed_iff_transitive T.r).mp
    intro A hA B hB
    rw [he] at hA hB ⊢
    exact (componentAlgebra T).mul_mem hA hB
  · intro ht
    have he : productLength T 1 = (componentAlgebra T).toSubmodule := by
      simpa [productLength, generatedAlgebra_eq_components] using
        (transitive_generated_recovery T ht).symm
    have hle := (propagation_isLeast T).2 ⟨Nat.zero_lt_one,he⟩
    have hlo := (propagation_isLeast T).1.1
    omega

theorem SPT_T5_positive_propagation_formula (T : Tolerance X) [Nonempty X] :
    propagation T = max 1 (componentDiameter T) ∧
    IsLeast {k : ℕ | 0 < k ∧ productLength T k = (componentAlgebra T).toSubmodule}
      (propagation T) :=
  ⟨propagation_nonempty T,propagation_isLeast T⟩

end
end SurrogatePackaging.MatrixSupport
