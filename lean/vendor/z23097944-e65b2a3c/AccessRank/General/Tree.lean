import AccessRank.General.Transport
import Mathlib.Tactic

namespace AccessRank
namespace OrientedGraph

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge}

/-- The number of geometric-edge traversals in a D2-D7 walk. -/
def Walk.length : {a b : Vert} → G.Walk a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc w _ _ _ => w.length + 1

/-- A rooted spanning tree is stored by one parent edge and a decreasing
depth at each non-root vertex. The parent edge may be traversed against its
declared orientation. -/
structure RootedSpanningTree (G : OrientedGraph Vert Edge) (b : Vert) where
  depth : Vert → ℕ
  parent : Vert → Option (Vert × Edge × Bool)
  root_depth : depth b = 0
  root_parent : parent b = none
  parent_spec : ∀ v, v ≠ b → ∃ p e forward,
    parent v = some (p, e, forward) ∧
    G.stepSource e forward = p ∧ G.stepTarget e forward = v ∧
    depth p < depth v

/-- Connectedness at `b` expressed in D2-D7's walk type. -/
def WalkConnected (G : OrientedGraph Vert Edge) (b : Vert) : Prop :=
  ∀ v, Nonempty (G.Walk b v)

/-- The shortest walk length from the root, available for every vertex of a
connected graph. -/
noncomputable def shortestDepth (G : OrientedGraph Vert Edge) (b : Vert)
    (hc : G.WalkConnected b) (v : Vert) : ℕ := by
  classical
  exact Nat.find (show ∃ d : ℕ, ∃ w : G.Walk b v, w.length = d from
    ⟨(Classical.choice (hc v)).length, Classical.choice (hc v), rfl⟩)

noncomputable def shortestWalk (G : OrientedGraph Vert Edge) (b : Vert)
    (hc : G.WalkConnected b) (v : Vert) : G.Walk b v := by
  classical
  exact Classical.choose (Nat.find_spec
    (show ∃ d : ℕ, ∃ w : G.Walk b v, w.length = d from
      ⟨(Classical.choice (hc v)).length, Classical.choice (hc v), rfl⟩))

theorem shortestWalk_length (G : OrientedGraph Vert Edge) (b : Vert)
    (hc : G.WalkConnected b) (v : Vert) :
    (G.shortestWalk b hc v).length = G.shortestDepth b hc v := by
  classical
  exact Classical.choose_spec (Nat.find_spec
    (show ∃ d : ℕ, ∃ w : G.Walk b v, w.length = d from
      ⟨(Classical.choice (hc v)).length, Classical.choice (hc v), rfl⟩))

/-- A non-root shortest walk has a last edge; its predecessor is strictly
closer to the root. -/
theorem shortest_parent_exists (G : OrientedGraph Vert Edge) (b : Vert)
    (hc : G.WalkConnected b) (v : Vert) (hv : v ≠ b) :
    ∃ p e forward,
      G.stepSource e forward = p ∧ G.stepTarget e forward = v ∧
      G.shortestDepth b hc p < G.shortestDepth b hc v := by
  classical
  have hw := G.shortestWalk_length b hc v
  cases hwalk : G.shortestWalk b hc v with
  | nil => exact False.elim (hv rfl)
  | snoc w0 e forward joined =>
    refine ⟨G.stepSource e forward, e, forward, rfl, rfl, ?_⟩
    have hshort : G.shortestDepth b hc (G.stepSource e forward) ≤ w0.length := by
      rw [joined]
      unfold shortestDepth
      exact Nat.find_le ⟨w0, rfl⟩
    rw [hwalk] at hw
    simp only [Walk.length] at hw
    omega

/-- Every connected finite D2-D7 graph has a rooted parent/depth spanning
tree, obtained by taking the last edge of a shortest walk. -/
noncomputable def rootedSpanningTreeOfConnected (G : OrientedGraph Vert Edge)
    (b : Vert) (hc : G.WalkConnected b) : G.RootedSpanningTree b := by
  classical
  let depth := G.shortestDepth b hc
  have hroot : depth b = 0 := by
    have hle : depth b ≤ 0 := by
      unfold depth shortestDepth
      exact Nat.find_le ⟨(.nil b : G.Walk b b), by simp [Walk.length]⟩
    omega
  have hparent (v : Vert) (hv : v ≠ b) :
      ∃ q : Vert × Edge × Bool,
        G.stepSource q.2.1 q.2.2 = q.1 ∧
        G.stepTarget q.2.1 q.2.2 = v ∧ depth q.1 < depth v := by
    obtain ⟨p, e, forward, hs, ht, hd⟩ :=
      G.shortest_parent_exists b hc v hv
    exact ⟨(p, e, forward), hs, ht, hd⟩
  let parent : Vert → Option (Vert × Edge × Bool) := fun v =>
    if h : v = b then none else
      some (Classical.choose (hparent v h))
  refine ⟨depth, parent, hroot, ?_, ?_⟩
  · simp [parent]
  · intro v hv
    let q := Classical.choose (hparent v hv)
    have hq := Classical.choose_spec (hparent v hv)
    refine ⟨q.1, q.2.1, q.2.2, ?_, hq.1, hq.2.1, hq.2.2⟩
    simp [parent, hv, q]

namespace RootedSpanningTree

theorem pathTransport_cast {n : ℕ} (L : GraphLocalSystem G n)
    {a c d : Vert} (h : c = d) (w : G.Walk a c) :
    L.pathTransport (h ▸ w) = L.pathTransport w := by
  cases h
  rfl

theorem parent_tuple_exists {b : Vert} (T : G.RootedSpanningTree b)
    (v : Vert) (hv : v ≠ b) :
    ∃ q : Vert × Edge × Bool,
      T.parent v = some q ∧
      G.stepSource q.2.1 q.2.2 = q.1 ∧
      G.stepTarget q.2.1 q.2.2 = v ∧
      T.depth q.1 < T.depth v := by
  obtain ⟨p, e, forward, hp, hs, ht, hd⟩ := T.parent_spec v hv
  exact ⟨(p, e, forward), hp, hs, ht, hd⟩

/-- The unique parent-chain walk from the root, constructed by well-founded
recursion on depth. -/
noncomputable def path {b : Vert} (T : G.RootedSpanningTree b) (v : Vert) :
    G.Walk b v := by
  classical
  by_cases hv : v = b
  · subst v
    exact .nil b
  · let q := Classical.choose (T.parent_tuple_exists v hv)
    have hq := Classical.choose_spec (T.parent_tuple_exists v hv)
    have w : G.Walk b (G.stepTarget q.2.1 q.2.2) :=
      .snoc (T.path q.1) q.2.1 q.2.2 hq.2.1
    exact hq.2.2.1 ▸ w
termination_by T.depth v
decreasing_by exact hq.2.2.2

theorem path_root {b : Vert} (T : G.RootedSpanningTree b) :
    T.path b = .nil b := by
  rw [path.eq_def]
  simp

/-- Transport along a parent-chain path extends transport along its parent
by exactly the parent edge, in the D2-D7 product order. -/
theorem pathTransport_parent {b : Vert} {n : ℕ} (T : G.RootedSpanningTree b)
    (L : GraphLocalSystem G n) (v p : Vert) (e : Edge) (forward : Bool)
    (hv : v ≠ b) (hp : T.parent v = some (p, e, forward)) :
    L.pathTransport (T.path v) =
      (L.pathTransport (T.path p)).trans (L.stepTransport e forward) := by
  classical
  let q := Classical.choose (T.parent_tuple_exists v hv)
  have hq := Classical.choose_spec (T.parent_tuple_exists v hv)
  have hqeq : q = (p, e, forward) := Option.some.inj (hq.1.symm.trans hp)
  rw [path.eq_def]
  simp only [dif_neg hv]
  change L.pathTransport
      (hq.2.2.1 ▸ ((T.path q.1).snoc q.2.1 q.2.2 hq.2.1)) = _
  have hcast : L.pathTransport
      (hq.2.2.1 ▸ ((T.path q.1).snoc q.2.1 q.2.2 hq.2.1)) =
      (L.pathTransport (T.path q.1)).trans (L.stepTransport q.2.1 q.2.2) := by
    rw [pathTransport_cast]
    simp [GraphLocalSystem.pathTransport]
  rw [hcast]
  have hqp : q.1 = p := congrArg Prod.fst hqeq
  have hqe : q.2.1 = e := congrArg (fun x : Vert × Edge × Bool => x.2.1) hqeq
  have hqd : q.2.2 = forward := congrArg (fun x : Vert × Edge × Bool => x.2.2) hqeq
  rw [hqp, hqe, hqd]

/-- A geometric edge is in the rooted tree when it is recorded as a
non-root vertex's parent edge. -/
def IsTreeEdge {b : Vert} (T : G.RootedSpanningTree b) (e : Edge) : Prop :=
  ∃ v p forward, v ≠ b ∧ T.parent v = some (p, e, forward) ∧
    G.stepSource e forward = p ∧ G.stepTarget e forward = v

/-- The tree paths obey each selected edge transport in the frozen D2-D7
orientation, even if that edge is used backwards in the parent chain. -/
theorem pathTransport_tree_edge {b : Vert} {n : ℕ}
    (T : G.RootedSpanningTree b) (L : GraphLocalSystem G n)
    (e : Edge) (he : T.IsTreeEdge e) :
    L.pathTransport (T.path (G.target e)) =
      (L.pathTransport (T.path (G.source e))).trans (L.transport e) := by
  obtain ⟨v, p, forward, hv, hp, hs, ht⟩ := he
  have hpath := T.pathTransport_parent L v p e forward hv hp
  cases forward with
  | true =>
    simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget, ite_true] at hs ht
    subst p
    subst v
    simpa [GraphLocalSystem.stepTransport] using hpath
  | false =>
    simp only [OrientedGraph.stepSource, OrientedGraph.stepTarget,
      Bool.false_eq_true, ↓reduceIte] at hs ht
    subst p
    subst v
    simp only [GraphLocalSystem.stepTransport, Bool.false_eq_true, ↓reduceIte] at hpath
    calc
      L.pathTransport (T.path (G.target e)) =
          ((L.pathTransport (T.path (G.target e))).trans
            (L.transport e).symm).trans (L.transport e) := by
              ext z
              simp [LinearEquiv.trans_apply]
      _ = (L.pathTransport (T.path (G.source e))).trans (L.transport e) := by
        rw [hpath]

end RootedSpanningTree

end OrientedGraph
end AccessRank
