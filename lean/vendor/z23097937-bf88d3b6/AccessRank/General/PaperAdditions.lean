import AccessRank.General.Euler
import AccessRank.General.SignedRank
import AccessRank.General.CycleCriterion

namespace AccessRank

universe u v

variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge}

namespace GraphLocalSystem

variable {n : ℕ}

/-- On a connected D2-D7 graph, the actual cokernel `H1` has the additive
dimension formula with the common fixed space of every closed-walk holonomy.
Connectedness is the package's walk-connectedness, with no chosen paths as an
extra hypothesis. All dimensions and cardinalities are natural numbers. -/
theorem H1_finrank_fixedAll (L : GraphLocalSystem G n) (b : Vert)
    (hc : G.WalkConnected b) :
    Module.finrank ℚ L.H1 + n * Fintype.card Vert =
      n * Fintype.card Edge + Module.finrank ℚ (L.fixedAllHolonomies b) := by
  classical
  have heuler := General.graph_euler_identity G n L
  rw [(L.H0EquivFixedAll b (fun v => Classical.choice (hc v))).finrank_eq] at heuler
  simpa only [Nat.add_comm] using heuler.symm

/-- The equivalent additive `H1` formula using the fundamental-cycle fixed
space of the spanning tree constructed from connectedness. -/
theorem H1_finrank_fixedFundamental (L : GraphLocalSystem G n) (b : Vert)
    (hc : G.WalkConnected b) :
    Module.finrank ℚ L.H1 + n * Fintype.card Vert =
      n * Fintype.card Edge + Module.finrank ℚ
        (L.fixedFundamentalHolonomies (G.rootedSpanningTreeOfConnected b hc)) := by
  have heuler := General.graph_euler_identity G n L
  rw [(L.H0EquivFundamentalOfConnected b hc).finrank_eq] at heuler
  simpa only [Nat.add_comm] using heuler.symm

/-- For the actual D2-D7 graph complex, an edge datum is solvable exactly
when its class in the cokernel `H1 = coker delta` is zero. Unlike the Cech
complex, the graph has no degree-two closedness condition to impose. -/
theorem solvable_iff_zero_H1_class (L : GraphLocalSystem G n)
    (c : Edge → Fin n → ℚ) :
    L.Solvable c ↔ (Submodule.Quotient.mk c : L.H1) = 0 := by
  change c ∈ L.delta.range ↔ _
  rw [Submodule.Quotient.mk_eq_zero]

/-- The twisted fundamental-cycle equations are exactly vanishing of the
graph `H1` class, with a single common base value for all non-tree edges. -/
theorem zero_H1_class_iff_common_base_cycle_equations (L : GraphLocalSystem G n)
    {b : Vert} (T : G.RootedSpanningTree b) (c : Edge → Fin n → ℚ) :
    (Submodule.Quotient.mk c : L.H1) = 0 ↔
      ∃ z : Fin n → ℚ, ∀ e, ¬T.IsTreeEdge e →
        z - L.fundamentalHolonomy T e z = L.cycleSigma T c e :=
  (L.solvable_iff_zero_H1_class c).symm.trans
    (L.solvable_iff_common_base_cycle_equations T c)

end GraphLocalSystem

namespace SignedProbeGraph

/-- D2-D8 edge signs act as invertible scalar transports on the rank-one
fiber. Their inverses are the same signs, because `s_e * s_e = 1`. -/
def signTransport (S : SignedProbeGraph G) (e : Edge) :
    (Fin 1 → ℚ) ≃ₗ[ℚ] (Fin 1 → ℚ) where
  toFun x := S.sign e • x
  invFun x := S.sign e • x
  left_inv x := by
    change S.sign e • (S.sign e • x) = x
    rw [smul_smul, S.sign_sq_one, one_smul]
  right_inv x := by
    change S.sign e • (S.sign e • x) = x
    rw [smul_smul, S.sign_sq_one, one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' a x := by
    simp only [RingHom.id_apply]
    exact smul_comm _ _ _

/-- A signed probe graph viewed as its actual D2-D7 rank-one local system. -/
def toLocalSystem (S : SignedProbeGraph G) : GraphLocalSystem G 1 where
  transport := S.signTransport

@[simp] theorem toLocalSystem_transport_apply (S : SignedProbeGraph G)
    (e : Edge) (x : Fin 1 → ℚ) (i : Fin 1) :
    S.toLocalSystem.transport e x i = S.sign e * x i := rfl

/-- Evaluation at the sole fiber coordinate identifies the local-system `H0`
with the kernel of the original signed-probe readout, including disconnected
graphs, isolated vertices, loops, and parallel edges. -/
def H0EquivReadoutKernel (S : SignedProbeGraph G) :
    S.toLocalSystem.H0 ≃ₗ[ℚ] S.accessPresentation.readout.ker where
  toFun x := ⟨fun v => x.1 v 0, by
    apply (S.mem_readout_ker_iff _).mpr
    intro e
    have he := congrArg (fun f : Edge → Fin 1 → ℚ => f e 0) x.2
    change x.1 (G.target e) 0 - S.sign e * x.1 (G.source e) 0 = 0 at he
    exact sub_eq_zero.mp he⟩
  invFun x := ⟨fun v _ => x.1 v, by
    apply LinearMap.mem_ker.mpr
    ext e i
    change x.1 (G.target e) - S.sign e * x.1 (G.source e) = 0
    exact sub_eq_zero.mpr ((S.mem_readout_ker_iff _).mp x.2 e)⟩
  left_inv x := by
    apply Subtype.ext
    funext v i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv x := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

/-- Every balanced component contributes exactly one dimension to the actual
rank-one local-system `H0`; unbalanced components contribute zero. -/
theorem rankOne_H0_finrank (S : SignedProbeGraph G) :
    Module.finrank ℚ S.toLocalSystem.H0 = S.balancedComponentCount := by
  rw [S.H0EquivReadoutKernel.finrank_eq, S.signedKernelEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  change Fintype.card S.balancedComponents = S.balancedComponentCount
  rw [Fintype.card_coe]
  rfl

/-- The signed-graph `H1` formula for every finite graph, without any
connectedness assumption. It uses the actual cokernel of the rank-one
local-system coboundary and the declared number of balanced components. -/
theorem rankOne_H1_finrank (S : SignedProbeGraph G) :
    Module.finrank ℚ S.toLocalSystem.H1 + Fintype.card Vert =
      Fintype.card Edge + S.balancedComponentCount := by
  have heuler := General.graph_euler_identity G 1 S.toLocalSystem
  rw [S.rankOne_H0_finrank] at heuler
  simpa only [one_mul, Nat.add_comm] using heuler.symm

end SignedProbeGraph

end AccessRank
