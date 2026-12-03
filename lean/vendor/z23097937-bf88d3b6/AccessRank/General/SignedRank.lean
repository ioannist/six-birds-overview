import AccessRank.General.Holonomy
import Mathlib.Tactic

namespace AccessRank
namespace SignedProbeGraph

open Classical

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge}

theorem sign_sq_one (S : SignedProbeGraph G) (e : Edge) :
    S.sign e * S.sign e = 1 := by
  rcases S.sign_pm e with h | h <;> rw [h] <;> norm_num

theorem walkSign_append (S : SignedProbeGraph G)
    {a b c : Vert} (w : G.Walk a b) (v : G.Walk b c) :
    S.walkSign (w.append v) = S.walkSign w * S.walkSign v := by
  induction v with
  | nil => simp [OrientedGraph.Walk.append]
  | snoc v e forward joined ih =>
    simp [OrientedGraph.Walk.append, ih]
    ring

theorem walkSign_reverseStep (S : SignedProbeGraph G)
    (e : Edge) (forward : Bool) :
    S.walkSign (OrientedGraph.Walk.reverseStep (G := G) e forward) = S.sign e := by
  cases forward <;> simp [OrientedGraph.Walk.reverseStep, walkSign]

theorem walkSign_reverse (S : SignedProbeGraph G)
    {a b : Vert} (w : G.Walk a b) :
    S.walkSign w.reverse = S.walkSign w := by
  induction w with
  | nil => simp [OrientedGraph.Walk.reverse]
  | snoc w e forward joined ih =>
    cases joined
    simp [OrientedGraph.Walk.reverse, S.walkSign_append,
      S.walkSign_reverseStep, ih, mul_comm]

theorem walkSign_sq_one (S : SignedProbeGraph G)
    {a b : Vert} (w : G.Walk a b) :
    S.walkSign w * S.walkSign w = 1 := by
  induction w with
  | nil => simp
  | snoc w e forward joined ih =>
    simp only [walkSign_snoc]
    calc
      (S.sign e * S.walkSign w) * (S.sign e * S.walkSign w) =
          (S.sign e * S.sign e) * (S.walkSign w * S.walkSign w) := by ring
      _ = 1 := by rw [S.sign_sq_one, ih]; ring

theorem component_eq_of_walk (S : SignedProbeGraph G)
    {b v : Vert} (w : G.Walk b v) :
    S.component b = S.component v := by
  ext x
  constructor
  · rintro ⟨u⟩
    exact ⟨w.reverse.append u⟩
  · rintro ⟨u⟩
    exact ⟨w.append u⟩

/-- A signed parallel state is determined along any walk by its starting
value and the product of traversed signs. -/
theorem signed_parallel_walk (S : SignedProbeGraph G)
    (x : Vert → ℚ)
    (hx : ∀ e, x (G.target e) = S.sign e * x (G.source e))
    {a b : Vert} (w : G.Walk a b) :
    x b = S.walkSign w * x a := by
  induction w with
  | nil => simp
  | snoc w e forward joined ih =>
    cases joined
    cases forward with
    | true =>
      change x (G.source e) = S.walkSign w * x a at ih
      calc
        x (G.stepTarget e true) = S.sign e * x (G.source e) := hx e
        _ = S.sign e * (S.walkSign w * x a) := by rw [ih]
        _ = S.walkSign (w.snoc e true rfl) * x a := by
          simp [walkSign, mul_assoc]
    | false =>
      change x (G.target e) = S.walkSign w * x a at ih
      have hback : x (G.source e) = S.sign e * x (G.target e) := by
        calc
          x (G.source e) = (S.sign e * S.sign e) * x (G.source e) := by
            rw [S.sign_sq_one e]; ring
          _ = S.sign e * (S.sign e * x (G.source e)) := by ring
          _ = S.sign e * x (G.target e) := by rw [← hx e]
      calc
        x (G.stepTarget e false) = S.sign e * x (G.target e) := hback
        _ = S.sign e * (S.walkSign w * x a) := by rw [ih]
        _ = S.walkSign (w.snoc e false rfl) * x a := by
          simp [walkSign, mul_assoc]

/-- A non-balanced component forces every signed parallel state to vanish
at its base vertex. -/
theorem signed_parallel_zero_of_unbalanced (S : SignedProbeGraph G)
    (x : Vert → ℚ)
    (hx : ∀ e, x (G.target e) = S.sign e * x (G.source e))
    (b : Vert) (hb : ¬S.BalancedAt b) : x b = 0 := by
  unfold BalancedAt at hb
  push_neg at hb
  obtain ⟨w, hw⟩ := hb
  have hloop := S.signed_parallel_walk x hx w
  have hsign := S.walkSign_sq_one w
  have hneq : S.walkSign w = -1 := by
    have hpm : S.walkSign w = 1 ∨ S.walkSign w = -1 :=
      mul_self_eq_one_iff.mp hsign
    exact hpm.resolve_left hw
  -- A loop of sign -1 identifies a value with its negative.
  rw [hneq] at hloop
  linarith

theorem walkSign_path_independent (S : SignedProbeGraph G)
    {b v : Vert} (hb : S.BalancedAt b)
    (p q : G.Walk b v) : S.walkSign p = S.walkSign q := by
  have hloop := hb (p.append q.reverse)
  rw [S.walkSign_append, S.walkSign_reverse] at hloop
  have hsq := S.walkSign_sq_one q
  calc
    S.walkSign p = S.walkSign p * (S.walkSign q * S.walkSign q) := by rw [hsq]; ring
    _ = (S.walkSign p * S.walkSign q) * S.walkSign q := by ring
    _ = S.walkSign q := by rw [hloop]; ring

theorem balancedAt_of_walk (S : SignedProbeGraph G)
    {b v : Vert} (hb : S.BalancedAt b) (p : G.Walk b v) :
    S.BalancedAt v := by
  intro w
  have h := hb ((p.append w).append p.reverse)
  rw [S.walkSign_append, S.walkSign_append, S.walkSign_reverse] at h
  have hsq := S.walkSign_sq_one p
  have hp : S.walkSign p ≠ 0 := by
    intro hz
    rw [hz] at hsq
    norm_num at hsq
  calc
    S.walkSign w = (S.walkSign p * S.walkSign p) * S.walkSign w := by rw [hsq]; ring
    _ = (S.walkSign p * S.walkSign w) * S.walkSign p := by ring
    _ = 1 := h

theorem balancedAt_iff_of_walk (S : SignedProbeGraph G)
    {b v : Vert} (p : G.Walk b v) :
    S.BalancedAt b ↔ S.BalancedAt v := by
  constructor
  · intro hb; exact S.balancedAt_of_walk hb p
  · intro hv; exact S.balancedAt_of_walk hv p.reverse

theorem component_eq_of_edge (S : SignedProbeGraph G) (e : Edge) :
    S.component (G.source e) = S.component (G.target e) :=
  S.component_eq_of_walk (.snoc (.nil _) e true rfl)

/-- The sign potential based at `b`, extended by zero outside its component. -/
noncomputable def potential (S : SignedProbeGraph G) (b v : Vert) : ℚ := by
  classical
  exact if h : Nonempty (G.Walk b v) then S.walkSign (Classical.choice h) else 0

theorem potential_of_path (S : SignedProbeGraph G) {b v : Vert}
    (hb : S.BalancedAt b) (p : G.Walk b v) :
    S.potential b v = S.walkSign p := by
  classical
  unfold potential
  have h : Nonempty (G.Walk b v) := ⟨p⟩
  simp only [dif_pos h]
  exact S.walkSign_path_independent hb (Classical.choice ⟨p⟩) p

theorem potential_outside (S : SignedProbeGraph G) {b v : Vert}
    (h : v ∉ S.component b) : S.potential b v = 0 := by
  classical
  simp only [potential, component, Set.mem_setOf_eq] at *
  exact dif_neg h

theorem potential_self (S : SignedProbeGraph G) (b : Vert)
    (hb : S.BalancedAt b) : S.potential b b = 1 := by
  rw [S.potential_of_path hb (.nil b)]
  simp

theorem potential_edge (S : SignedProbeGraph G) (b : Vert)
    (hb : S.BalancedAt b) (e : Edge) :
    S.potential b (G.target e) = S.sign e * S.potential b (G.source e) := by
  classical
  by_cases hs : G.source e ∈ S.component b
  · obtain ⟨p⟩ := hs
    let q : G.Walk b (G.target e) := .snoc p e true rfl
    rw [S.potential_of_path hb p, S.potential_of_path hb q]
    simp [q]
  · have ht : G.target e ∉ S.component b := by
      intro ht
      obtain ⟨p⟩ := ht
      exact hs ⟨p.append (OrientedGraph.Walk.reverseStep (G := G) e true)⟩
    rw [S.potential_outside hs, S.potential_outside ht]
    ring

noncomputable def balancedComponents (S : SignedProbeGraph G) : Finset (Set Vert) := by
  classical
  exact (Finset.univ.filter S.BalancedAt).image S.component

noncomputable def balancedRep (S : SignedProbeGraph G)
    (C : S.balancedComponents) : Vert := by
  classical
  have h : ∃ b, S.BalancedAt b ∧ S.component b = C.1 := by
    have hm : C.1 ∈ (Finset.univ.filter S.BalancedAt).image S.component := C.2
    obtain ⟨b, hb, hc⟩ := Finset.mem_image.mp hm
    exact ⟨b, (Finset.mem_filter.mp hb).2, hc⟩
  exact Classical.choose h

theorem balancedRep_balanced (S : SignedProbeGraph G)
    (C : S.balancedComponents) : S.BalancedAt (S.balancedRep C) := by
  classical
  unfold balancedRep
  exact (Classical.choose_spec (show ∃ b, S.BalancedAt b ∧ S.component b = C.1 by
    have hm : C.1 ∈ (Finset.univ.filter S.BalancedAt).image S.component := C.2
    obtain ⟨b, hb, hc⟩ := Finset.mem_image.mp hm
    exact ⟨b, (Finset.mem_filter.mp hb).2, hc⟩)).1

theorem balancedRep_component (S : SignedProbeGraph G)
    (C : S.balancedComponents) : S.component (S.balancedRep C) = C.1 := by
  classical
  unfold balancedRep
  exact (Classical.choose_spec (show ∃ b, S.BalancedAt b ∧ S.component b = C.1 by
    have hm : C.1 ∈ (Finset.univ.filter S.BalancedAt).image S.component := C.2
    obtain ⟨b, hb, hc⟩ := Finset.mem_image.mp hm
    exact ⟨b, (Finset.mem_filter.mp hb).2, hc⟩)).2

theorem balanced_component_mem (S : SignedProbeGraph G) (b : Vert)
    (hb : S.BalancedAt b) : S.component b ∈ S.balancedComponents := by
  classical
  simp only [balancedComponents, Finset.mem_image]
  exact ⟨b, by simp [hb], rfl⟩

theorem balanced_iff_component_mem (S : SignedProbeGraph G) (b : Vert) :
    S.BalancedAt b ↔ S.component b ∈ S.balancedComponents := by
  classical
  constructor
  · exact S.balanced_component_mem b
  · intro h
    obtain ⟨a, ha, heq⟩ := (Finset.mem_image.mp h)
    have hba : S.BalancedAt a := (Finset.mem_filter.mp ha).2
    have hwalk : b ∈ S.component a := by
      rw [heq]
      exact ⟨.nil b⟩
    obtain ⟨p⟩ := hwalk
    exact S.balancedAt_of_walk hba p

theorem mem_readout_ker_iff (S : SignedProbeGraph G) (x : Vert → ℚ) :
    x ∈ S.accessPresentation.readout.ker ↔
      ∀ e, x (G.target e) = S.sign e * x (G.source e) := by
  constructor
  · intro hx e
    have he := congrArg (fun y : Edge → ℚ => y e) hx
    exact sub_eq_zero.mp he
  · intro hx
    change S.accessPresentation.readout x = 0
    funext e
    exact sub_eq_zero.mpr (hx e)

theorem potential_mem_ker (S : SignedProbeGraph G) (b : Vert)
    (hb : S.BalancedAt b) :
    (S.potential b) ∈ S.accessPresentation.readout.ker := by
  rw [S.mem_readout_ker_iff]
  exact S.potential_edge b hb

theorem potential_rep_eval (S : SignedProbeGraph G)
    (C D : S.balancedComponents) :
    S.potential (S.balancedRep D) (S.balancedRep C) = if C = D then 1 else 0 := by
  classical
  by_cases h : C = D
  · subst D
    simp [S.potential_self, S.balancedRep_balanced]
  · have hout : S.balancedRep C ∉ S.component (S.balancedRep D) := by
      intro hm
      obtain ⟨p⟩ := hm
      have heq := S.component_eq_of_walk p
      rw [S.balancedRep_component, S.balancedRep_component] at heq
      apply h
      exact Subtype.ext heq.symm
    simp [h, S.potential_outside hout]

/-- Evaluate at one representative of each balanced component. -/
noncomputable def kernelEvaluation (S : SignedProbeGraph G) :
    S.accessPresentation.readout.ker →ₗ[ℚ] (S.balancedComponents → ℚ) where
  toFun x C := x.1 (S.balancedRep C)
  map_add' x y := by ext C; rfl
  map_smul' c x := by ext C; rfl

/-- D2-T3.4: signed parallel states have one scalar per balanced component. -/
noncomputable def signedKernelEquiv (S : SignedProbeGraph G) :
    S.accessPresentation.readout.ker ≃ₗ[ℚ] (S.balancedComponents → ℚ) := by
  classical
  apply LinearEquiv.ofBijective S.kernelEvaluation
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext v
    have hx : ∀ e, x.1 (G.target e) = S.sign e * x.1 (G.source e) :=
      (S.mem_readout_ker_iff x.1).mp x.2
    have hy : ∀ e, y.1 (G.target e) = S.sign e * y.1 (G.source e) :=
      (S.mem_readout_ker_iff y.1).mp y.2
    by_cases hb : S.BalancedAt v
    · let C : S.balancedComponents := ⟨S.component v, S.balanced_component_mem v hb⟩
      have hv : v ∈ S.component (S.balancedRep C) := by
        rw [S.balancedRep_component]
        exact ⟨.nil v⟩
      obtain ⟨p⟩ := hv
      have hbase : x.1 (S.balancedRep C) = y.1 (S.balancedRep C) :=
        congrArg (fun f : S.balancedComponents → ℚ => f C) hxy
      calc
        x.1 v = S.walkSign p * x.1 (S.balancedRep C) := S.signed_parallel_walk x.1 hx p
        _ = S.walkSign p * y.1 (S.balancedRep C) := by rw [hbase]
        _ = y.1 v := (S.signed_parallel_walk y.1 hy p).symm
    · rw [S.signed_parallel_zero_of_unbalanced x.1 hx v hb,
        S.signed_parallel_zero_of_unbalanced y.1 hy v hb]
  · intro z
    let x : Vert → ℚ := fun v => ∑ C : S.balancedComponents,
      z C * S.potential (S.balancedRep C) v
    have hx : x ∈ S.accessPresentation.readout.ker := by
      rw [S.mem_readout_ker_iff]
      intro e
      simp only [x]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      rw [S.potential_edge _ (S.balancedRep_balanced _) e]
      ring
    refine ⟨⟨x, hx⟩, ?_⟩
    funext C
    change x (S.balancedRep C) = z C
    simp only [x, S.potential_rep_eval]
    simp

/-- D2-T3.4: the signed-probe rank is vertices minus balanced components. -/
theorem signed_access_rank (S : SignedProbeGraph G) :
    S.accessPresentation.accessRank =
      Fintype.card Vert - S.balancedComponentCount := by
  have hr := LinearMap.finrank_range_add_finrank_ker S.accessPresentation.readout
  rw [← S.accessPresentation.accessRank_eq_readout_range] at hr
  have hk : Module.finrank ℚ S.accessPresentation.readout.ker =
      S.balancedComponentCount := by
    rw [S.signedKernelEquiv.finrank_eq]
    rw [Module.finrank_fintype_fun_eq_card]
    change Fintype.card S.balancedComponents = S.balancedComponentCount
    rw [Fintype.card_coe]
    rfl
  rw [hk] at hr
  simp only [Module.finrank_fintype_fun_eq_card] at hr
  omega

theorem walkSign_eq_one_of_all_positive (S : SignedProbeGraph G)
    (hpos : ∀ e, S.sign e = 1) {a b : Vert} (w : G.Walk a b) :
    S.walkSign w = 1 := by
  induction w with
  | nil => simp
  | snoc w e forward joined ih => simp [S.walkSign_snoc, hpos e, ih]

/-- D2-T3.4, all-positive case: the usual incidence rank is vertices minus
the number of connected components. -/
theorem positive_access_rank (S : SignedProbeGraph G)
    (hpos : ∀ e, S.sign e = 1) :
    S.accessPresentation.accessRank = Fintype.card Vert - S.componentCount := by
  have hbal : ∀ b, S.BalancedAt b := by
    intro b w
    exact S.walkSign_eq_one_of_all_positive hpos w
  have hcount : S.balancedComponentCount = S.componentCount := by
    unfold balancedComponentCount componentCount
    congr 1
    have hfilter : Finset.univ.filter S.BalancedAt = Finset.univ := by
      ext b
      simp [hbal b]
    rw [hfilter]
  rw [S.signed_access_rank, hcount]

/-- D2-T3.4, pointwise tolerance bridge: the ordinary component-count rank
holds precisely when every signed component is balanced. -/
theorem access_rank_eq_component_count_iff_balanced (S : SignedProbeGraph G) :
    S.accessPresentation.accessRank = Fintype.card Vert - S.componentCount ↔
      ∀ b, S.BalancedAt b := by
  classical
  let B := S.balancedComponents
  let C := Finset.univ.image S.component
  have hsub : B ⊆ C := by
    intro X hX
    change X ∈ (Finset.univ.filter S.BalancedAt).image S.component at hX
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hbc : B.card ≤ C.card := Finset.card_le_card hsub
  have hcv : C.card ≤ Fintype.card Vert := by
    simpa [C] using (Finset.card_image_le (s := (Finset.univ : Finset Vert))
      (f := S.component))
  have hbal : (∀ b, S.BalancedAt b) ↔ B = C := by
    constructor
    · intro h
      unfold B C balancedComponents
      congr 1
      ext b
      simp [h b]
    · intro h b
      apply (S.balanced_iff_component_mem b).2
      change S.component b ∈ B
      rw [h]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  rw [S.signed_access_rank]
  change Fintype.card Vert - B.card = Fintype.card Vert - C.card ↔ _
  rw [hbal]
  constructor
  · intro heq
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  · intro h
    rw [h]

end SignedProbeGraph
end AccessRank
