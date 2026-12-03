import AccessRank.General.Holonomy
import Mathlib.Tactic

namespace AccessRank
namespace GraphLocalSystem

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge} {n : ℕ} {b : Vert}

/-- The additive defect contributed by one tree step. For a reversed
traversal, solving `x_t - T_e x_s = c_e` contributes `-T_e⁻¹ c_e`. -/
def stepShift (L : GraphLocalSystem G n) (c : Edge → Fin n → ℚ)
    (e : Edge) (forward : Bool) : Fin n → ℚ :=
  if forward then c e else -(L.transport e).symm (c e)

/-- The inhomogeneous part of the tree solution, with zero base value. -/
noncomputable def treeShift (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ) (v : Vert) :
    Fin n → ℚ := by
  classical
  by_cases hv : v = b
  · exact 0
  · let q := Classical.choose (T.parent_tuple_exists v hv)
    have hq := Classical.choose_spec (T.parent_tuple_exists v hv)
    exact L.stepTransport q.2.1 q.2.2 (L.treeShift T c q.1) +
      L.stepShift c q.2.1 q.2.2
termination_by T.depth v
decreasing_by exact hq.2.2.2

theorem treeShift_root (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ) :
    L.treeShift T c b = 0 := by
  rw [treeShift.eq_def]
  simp

theorem treeShift_parent (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (v p : Vert) (e : Edge) (forward : Bool)
    (hv : v ≠ b) (hp : T.parent v = some (p, e, forward)) :
    L.treeShift T c v =
      L.stepTransport e forward (L.treeShift T c p) +
        L.stepShift c e forward := by
  classical
  let q := Classical.choose (T.parent_tuple_exists v hv)
  have hq := Classical.choose_spec (T.parent_tuple_exists v hv)
  have hqeq : q = (p, e, forward) := Option.some.inj (hq.1.symm.trans hp)
  rw [treeShift.eq_def]
  simp only [dif_neg hv]
  have hqp : q.1 = p := congrArg Prod.fst hqeq
  have hqe : q.2.1 = e := congrArg (fun x : Vert × Edge × Bool => x.2.1) hqeq
  have hqd : q.2.2 = forward := congrArg (fun x : Vert × Edge × Bool => x.2.2) hqeq
  change L.stepTransport q.2.1 q.2.2 (L.treeShift T c q.1) +
    L.stepShift c q.2.1 q.2.2 = _
  rw [hqp, hqe, hqd]

/-- The tree shift solves the defect equation on every tree edge. -/
theorem treeShift_tree_edge (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (e : Edge) (he : T.IsTreeEdge e) :
    L.treeShift T c (G.target e) -
      L.transport e (L.treeShift T c (G.source e)) = c e := by
  obtain ⟨v, p, forward, hv, hp, hs, ht⟩ := he
  have hstep := L.treeShift_parent T c v p e forward hv hp
  cases forward with
  | true =>
    simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget,
      ↓reduceIte] at hs ht
    subst p
    subst v
    simpa [stepShift, stepTransport, sub_eq_add_neg] using congrArg
      (fun x : Fin n → ℚ => x - L.transport e (L.treeShift T c (G.source e))) hstep
  | false =>
    simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget,
      Bool.false_eq_true, ↓reduceIte] at hs ht
    subst p
    subst v
    simp only [stepShift, stepTransport, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [hstep]
    simp

/-- The unique tree solution parameterized by a common base value. -/
noncomputable def treeSection (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (z : Fin n → ℚ) (v : Vert) : Fin n → ℚ :=
  L.pathTransport (T.path v) z + L.treeShift T c v

theorem treeSection_root (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (z : Fin n → ℚ) : L.treeSection T c z b = z := by
  simp [treeSection, T.path_root, L.treeShift_root, pathTransport]

/-- D2-T3.5: the tree solution meets every selected tree constraint. -/
theorem treeSection_tree_edge (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (z : Fin n → ℚ) (e : Edge) (he : T.IsTreeEdge e) :
    (L.delta (L.treeSection T c z)) e = c e := by
  have hp := T.pathTransport_tree_edge L e he
  have hq := L.treeShift_tree_edge T c e he
  change L.treeSection T c z (G.target e) -
    L.transport e (L.treeSection T c z (G.source e)) = c e
  simp only [treeSection]
  have hpz := congrArg (fun f : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) => f z) hp
  simp only [LinearEquiv.trans_apply] at hpz
  calc
    L.pathTransport (T.path (G.target e)) z + L.treeShift T c (G.target e) -
        L.transport e (L.pathTransport (T.path (G.source e)) z +
          L.treeShift T c (G.source e)) =
        (L.pathTransport (T.path (G.target e)) z -
          L.transport e (L.pathTransport (T.path (G.source e)) z)) +
        (L.treeShift T c (G.target e) -
          L.transport e (L.treeShift T c (G.source e))) := by
            simp only [map_add]
            abel
    _ = c e := by rw [hpz, hq]; simp

/-- The transported defect of a non-tree edge in the frozen sign and
path-product convention. -/
noncomputable def cycleSigma (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (e : Edge) : Fin n → ℚ :=
  (L.pathTransport (T.path (G.target e))).symm
    (c e - L.treeShift T c (G.target e) +
      L.transport e (L.treeShift T c (G.source e)))

/-- The single-edge cycle equation after solving the tree constraints. -/
theorem treeSection_edge_iff_cycleEquation (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (z : Fin n → ℚ) (e : Edge) :
    (L.delta (L.treeSection T c z)) e = c e ↔
      z - L.fundamentalHolonomy T e z = L.cycleSigma T c e := by
  let pt := L.pathTransport (T.path (G.target e))
  let ps := L.pathTransport (T.path (G.source e))
  let te := L.transport e
  let qt := L.treeShift T c (G.target e)
  let qs := L.treeShift T c (G.source e)
  change pt z + qt - te (ps z + qs) = c e ↔
    z - pt.symm (te (ps z)) = pt.symm (c e - qt + te qs)
  constructor
  · intro h
    have h' := congrArg pt.symm h
    simp only [map_sub, map_add, pt.symm_apply_apply] at h'
    simp only [map_sub, map_add]
    linear_combination h'
  · intro h
    have h' := congrArg pt h
    simp only [map_sub, map_add, pt.apply_symm_apply] at h'
    simp only [map_add]
    linear_combination h'

/-- A solution of all tree-edge equations is the tree solution with its own
base value. -/
theorem eq_treeSection_of_tree_edges (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ)
    (x : Vert → Fin n → ℚ)
    (hx : ∀ e, T.IsTreeEdge e → (L.delta x) e = c e) :
    ∀ v, x v = L.treeSection T c (x b) v := by
  classical
  have hind : ∀ d : ℕ, ∀ v, T.depth v = d →
      x v = L.treeSection T c (x b) v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd
      by_cases hv : v = b
      · subst v
        simp [L.treeSection_root]
      obtain ⟨p, e, forward, hp, hs, ht, hdepth⟩ := T.parent_spec v hv
      have hprev : x p = L.treeSection T c (x b) p :=
        ih (T.depth p) (by omega) p rfl
      have htree : T.IsTreeEdge e := ⟨v, p, forward, hv, hp, hs, ht⟩
      have hedge := hx e htree
      have hpath := T.pathTransport_parent L v p e forward hv hp
      have hshift := L.treeShift_parent T c v p e forward hv hp
      cases forward with
      | true =>
        simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget,
          ↓reduceIte] at hs ht
        subst p
        subst v
        change x (G.target e) - L.transport e (x (G.source e)) = c e at hedge
        simp only [stepTransport, stepShift, ↓reduceIte] at hpath hshift
        have hprev' : x (G.source e) =
            L.pathTransport (T.path (G.source e)) (x b) +
              L.treeShift T c (G.source e) := hprev
        have hmap := congrArg (L.transport e) hprev'
        simp only [map_add] at hmap
        simp only [treeSection, hpath, hshift, LinearEquiv.trans_apply]
        linear_combination hedge + hmap
      | false =>
        simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget,
          Bool.false_eq_true, ↓reduceIte] at hs ht
        subst p
        subst v
        change x (G.target e) - L.transport e (x (G.source e)) = c e at hedge
        simp only [stepTransport, stepShift, Bool.false_eq_true, ↓reduceIte] at hpath hshift
        have hprev' : x (G.target e) =
            L.pathTransport (T.path (G.target e)) (x b) +
              L.treeShift T c (G.target e) := hprev
        have hmap := congrArg (L.transport e).symm hprev'
        simp only [map_add] at hmap
        simp only [treeSection, hpath, hshift, LinearEquiv.trans_apply]
        have hback := congrArg (L.transport e).symm hedge
        simp only [map_sub, LinearEquiv.symm_apply_apply] at hback
        linear_combination -1 * hback + hmap
  intro v
  exact hind (T.depth v) v rfl

/-- T3.5: an overlap datum is solvable exactly when one common base value
solves every non-tree twisted cycle equation. The holonomy is
`P_t⁻¹ T_e P_s`, and the right-hand side is
`P_t⁻¹(c_e - q_t + T_e q_s)` in the D2-D7 path order. -/
theorem solvable_iff_common_base_cycle_equations
    (L : GraphLocalSystem G n) (T : G.RootedSpanningTree b)
    (c : Edge → Fin n → ℚ) :
    L.Solvable c ↔
      ∃ z : Fin n → ℚ, ∀ e, ¬T.IsTreeEdge e →
        z - L.fundamentalHolonomy T e z = L.cycleSigma T c e := by
  constructor
  · rintro ⟨x, hx⟩
    change L.delta x = c at hx
    have hlocal (e : Edge) : (L.delta x) e = c e :=
      congrArg (fun f : Edge → Fin n → ℚ => f e) hx
    have htree := L.eq_treeSection_of_tree_edges T c x (by
      intro e _; exact hlocal e)
    refine ⟨x b, ?_⟩
    intro e _
    have heq : (L.delta (L.treeSection T c (x b))) e = c e := by
      simpa only [← funext htree] using hlocal e
    exact (L.treeSection_edge_iff_cycleEquation T c (x b) e).mp heq
  · rintro ⟨z, hz⟩
    refine ⟨L.treeSection T c z, ?_⟩
    funext e
    by_cases he : T.IsTreeEdge e
    · exact L.treeSection_tree_edge T c z e he
    · exact (L.treeSection_edge_iff_cycleEquation T c z e).mpr (hz e he)

/-- T3.5 on every connected finite graph, with the spanning tree supplied
by the shortest-walk existence theorem. -/
theorem solvable_iff_common_base_of_connected
    (L : GraphLocalSystem G n) (b : Vert) (hc : G.WalkConnected b)
    (c : Edge → Fin n → ℚ) :
    L.Solvable c ↔
      ∃ z : Fin n → ℚ, ∀ e,
        ¬(G.rootedSpanningTreeOfConnected b hc).IsTreeEdge e →
          z - L.fundamentalHolonomy (G.rootedSpanningTreeOfConnected b hc) e z =
            L.cycleSigma (G.rootedSpanningTreeOfConnected b hc) c e :=
  L.solvable_iff_common_base_cycle_equations
    (G.rootedSpanningTreeOfConnected b hc) c

end GraphLocalSystem
end AccessRank
