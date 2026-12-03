import AccessRank.General.Tree
import Mathlib.Tactic

namespace AccessRank
namespace GraphLocalSystem

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge} {n : ℕ} {b : Vert}

/-- The holonomy of the fundamental loop attached to a non-tree edge:
tree path to its source, the chosen forward edge, then reversed tree path
from its target. -/
noncomputable def fundamentalHolonomy (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (e : Edge) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
  ((L.pathTransport (T.path (G.source e))).trans (L.transport e)).trans
    (L.pathTransport (T.path (G.target e))).symm

/-- Common fixed space for the fundamental cycles of the rooted tree. -/
noncomputable def fixedFundamentalHolonomies (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) : Submodule ℚ (Fin n → ℚ) where
  carrier := {z | ∀ e, ¬T.IsTreeEdge e → L.fundamentalHolonomy T e z = z}
  zero_mem' := by intro e _; simp
  add_mem' := by intro x y hx hy e he; simp [hx e he, hy e he]
  smul_mem' := by intro c x hx e he; simp [hx e he]

/-- T3.1: fixing every fundamental cycle is equivalent to fixing every
closed walk. The proof uses the section determined by the tree paths, so
it covers loops with repeated edges and parallel geometric edges. -/
theorem fixedAll_iff_fixedFundamental (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) (z : Fin n → ℚ) :
    z ∈ L.fixedAllHolonomies b ↔ z ∈ L.fixedFundamentalHolonomies T := by
  constructor
  · intro hz e _
    let step : G.Walk (G.source e) (G.target e) :=
      .snoc (.nil _) e true rfl
    let loop : G.Walk b b :=
      (T.path (G.source e)).append (step.append (T.path (G.target e)).reverse)
    have hloop := hz loop
    change L.holonomy b loop z = z at hloop
    rw [holonomy, pathTransport_append, pathTransport_append,
      pathTransport_reverse] at hloop
    have hstep : L.pathTransport step = L.transport e := by
      simp [step, pathTransport, stepTransport]
    simpa [fundamentalHolonomy, hstep, step, LinearEquiv.trans_assoc] using hloop
  · intro hz
    let x : Vert → Fin n → ℚ := fun v => L.pathTransport (T.path v) z
    have hx : L.Parallel x := by
      intro e
      by_cases he : T.IsTreeEdge e
      · have htree := T.pathTransport_tree_edge L e he
        exact congrArg (fun f : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) => f z) htree
      · have hfund := hz e he
        change L.fundamentalHolonomy T e z = z at hfund
        have hmove := congrArg (L.pathTransport (T.path (G.target e))) hfund
        simpa [x, fundamentalHolonomy, LinearEquiv.trans_apply] using hmove.symm
    intro w
    have hparallel := parallel_fixed_all_holonomies L x hx b w
    have hbase : x b = z := by
      change L.pathTransport (T.path b) z = z
      rw [OrientedGraph.RootedSpanningTree.path.eq_def]
      simp [pathTransport]
    simpa [hbase] using hparallel

/-- T3.1: on any connected graph, evaluation at the base is the requested
linear equivalence with the fundamental-cycle fixed subspace. -/
noncomputable def H0EquivFundamental (L : GraphLocalSystem G n)
    (T : G.RootedSpanningTree b) :
    L.H0 ≃ₗ[ℚ] L.fixedFundamentalHolonomies T :=
  (L.H0EquivFixedAll b T.path).trans
    (LinearEquiv.ofEq (L.fixedAllHolonomies b)
      (L.fixedFundamentalHolonomies T) (by
        ext z
        exact L.fixedAll_iff_fixedFundamental T z))

/-- T3.1 for every connected finite D2-D7 graph: the spanning tree is
constructed from shortest walks, so no tree certificate is an extra premise. -/
noncomputable def H0EquivFundamentalOfConnected
    (L : GraphLocalSystem G n) (b : Vert)
    (hc : G.WalkConnected b) :
    L.H0 ≃ₗ[ℚ]
      L.fixedFundamentalHolonomies (G.rootedSpanningTreeOfConnected b hc) :=
  L.H0EquivFundamental (G.rootedSpanningTreeOfConnected b hc)

end GraphLocalSystem
end AccessRank
