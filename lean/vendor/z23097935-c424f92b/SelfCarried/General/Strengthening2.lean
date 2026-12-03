import SelfCarried.General.Strengthening
import Mathlib.Order.Preorder.Finite

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Every closed set missing a specified capability extends to an inclusion-
maximal closed set still missing that capability. -/
theorem Rules.exists_maximal_closed_missing (Q : Rules C R) (t : C)
    (X : Finset C) (hX : Q.Closed X) (ht : t ∉ X) :
    ∃ Y, X ⊆ Y ∧ Q.Closed Y ∧ t ∉ Y ∧
      ∀ Z, Q.Closed Z → t ∉ Z → Y ⊆ Z → Z = Y := by
  classical
  let family : Finset (Finset C) := Finset.univ.filter (fun Y => Q.Closed Y ∧ t ∉ Y)
  have hx : X ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, ht⟩
  obtain ⟨Y, hXY, hmax⟩ := family.exists_le_maximal hx
  have hy := (Finset.mem_filter.mp hmax.1).2
  refine ⟨Y, hXY, hy.1, hy.2, ?_⟩
  intro Z hZ htZ hYZ
  exact Finset.Subset.antisymm
    (hmax.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ, htZ⟩) hYZ) hYZ

/-- Every inclusion-minimal target siphon edge is the seed-pool intersection
of the complement of a maximal closed set missing some target capability. -/
theorem T3.minimalEdge_from_maximal_closed (Q : Rules C R) (A T H : Finset C)
    (hH : H ∈ T3.minimalEdges (T3.siphonEdges Q A T)) :
    ∃ t ∈ T, ∃ Y : Finset C, Q.Closed Y ∧ t ∉ Y ∧
      (∀ Z, Q.Closed Z → t ∉ Z → Y ⊆ Z → Z = Y) ∧ H = Yᶜ ∩ A := by
  classical
  obtain ⟨hHE, hmin⟩ := Finset.mem_filter.mp hH
  obtain ⟨X, hX, hXA⟩ := Finset.mem_image.mp hHE
  obtain ⟨hS, t, ht⟩ := (Finset.mem_filter.mp hX).2
  obtain ⟨Y, hXY, hY, htY, hmax⟩ := Q.exists_maximal_closed_missing t Xᶜ
    ((Q.siphon_iff_compl_closed X).mp hS)
    (by simpa using (Finset.mem_inter.mp ht).1)
  have hsub : Yᶜ ∩ A ⊆ H := by
    rw [← hXA]
    intro c hc
    have hcX : c ∈ X := by
      by_contra hn
      exact Finset.mem_compl.mp (Finset.mem_inter.mp hc).1
        (hXY (Finset.mem_compl.mpr hn))
    exact Finset.mem_inter.mpr ⟨hcX, (Finset.mem_inter.mp hc).2⟩
  have hSY : Q.Siphon Yᶜ := by
    apply (Q.siphon_iff_compl_closed Yᶜ).mpr
    simpa using hY
  have hE : Yᶜ ∩ A ∈ T3.siphonEdges Q A T := by
    apply Finset.mem_image.mpr
    refine ⟨Yᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSY, ?_⟩, rfl⟩
    exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr htY,
      (Finset.mem_inter.mp ht).2⟩⟩
  have heq : Yᶜ ∩ A = H := by
    by_contra hn
    exact hmin _ hE (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hn⟩)
  exact ⟨t, (Finset.mem_inter.mp ht).2, Y, hY, htY, hmax, heq.symm⟩

/-- Positive reciprocal contributions can be made smaller than any positive
rational gap above the pinwheel density `5/6`. -/
theorem exists_pinwheel_density_below (δ : ℚ) (hδ : (5 : ℚ) / 6 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ (1 : ℚ) / 2 + 1 / 3 + 1 / M < δ := by
  have hgap : 0 < δ - 5 / 6 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (δ - 5 / 6))
  have hMq : (0 : ℚ) < M := lt_trans (one_div_pos.mpr hgap) hM
  have hMn : 1 ≤ M := by exact_mod_cast hMq
  have hprod : (1 : ℚ) < (δ - 5 / 6) * M := by
    have := (div_lt_iff₀ hgap).mp hM
    nlinarith
  have hdiv : (1 : ℚ) / M < δ - 5 / 6 :=
    (div_lt_iff₀ hMq).mpr (by nlinarith)
  exact ⟨M, hMn, by linarith⟩

end SelfCarried
