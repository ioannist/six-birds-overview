import AccessRank.Graph
import Mathlib.Tactic

namespace AccessRank
namespace OrientedGraph

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge}

/-- Concatenation of D2-D7 walks, with the earlier walk traversed first. -/
def Walk.append {a b c : Vert} (w : G.Walk a b) : G.Walk b c → G.Walk a c
  | .nil _ => w
  | .snoc v e forward joined => .snoc (w.append v) e forward joined

/-- One reversed traversal of a geometric edge. -/
def Walk.reverseStep (e : Edge) (forward : Bool) :
    G.Walk (G.stepTarget e forward) (G.stepSource e forward) := by
  cases forward with
  | false => exact .snoc (.nil _) e true rfl
  | true => exact .snoc (.nil _) e false rfl

/-- Reverse every step and its order. -/
def Walk.reverse : {a b : Vert} → G.Walk a b → G.Walk b a
  | _, _, .nil b => .nil b
  | _, _, .snoc w e forward joined =>
      (Walk.reverseStep (G := G) e forward).append (joined ▸ w.reverse)

end OrientedGraph

namespace GraphLocalSystem

universe u v
variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge} {n : ℕ}

/-- Transport respects walk concatenation. -/
theorem pathTransport_append (L : GraphLocalSystem G n)
    {a b c : Vert} (w : G.Walk a b) (v : G.Walk b c) :
    L.pathTransport (w.append v) =
      (L.pathTransport w).trans (L.pathTransport v) := by
  induction v with
  | nil => simp [OrientedGraph.Walk.append, pathTransport]
  | snoc v e forward joined ih =>
    simpa [OrientedGraph.Walk.append, pathTransport, ih] using
      (LinearEquiv.trans_assoc (L.pathTransport w) (L.pathTransport v)
        (L.stepTransport e forward)).symm

/-- Transport around a reversed path is the inverse transport. -/
theorem pathTransport_reverse (L : GraphLocalSystem G n)
    {a b : Vert} (w : G.Walk a b) :
    L.pathTransport w.reverse = (L.pathTransport w).symm := by
  induction w with
  | nil => simp [OrientedGraph.Walk.reverse, pathTransport]
  | snoc w e forward joined ih =>
    cases joined
    cases forward <;>
      simp [OrientedGraph.Walk.reverse, OrientedGraph.Walk.reverseStep,
        pathTransport_append, pathTransport, stepTransport, ih,
        LinearEquiv.trans_symm]

/-- A parallel section transports along every D2-D7 walk, including
reversed traversals. -/
theorem parallel_path (L : GraphLocalSystem G n)
    (x : Vert → Fin n → ℚ) (hx : L.Parallel x)
    {a b : Vert} (w : G.Walk a b) :
    x b = L.pathTransport w (x a) := by
  induction w with
  | nil => simp [pathTransport]
  | snoc w e forward joined ih =>
    cases joined
    cases forward with
    | false =>
      have he := hx e
      change x (G.target e) = L.transport e (x (G.source e)) at he
      have hback := congrArg (L.transport e).symm he
      simp only [LinearEquiv.symm_apply_apply] at hback
      simpa [pathTransport, stepTransport, ← ih] using hback.symm
    | true =>
      simpa [pathTransport, stepTransport, ← ih] using hx e

/-- Every parallel section has a base value fixed by every closed-walk
holonomy. This implication needs no tree choice. -/
theorem parallel_fixed_all_holonomies (L : GraphLocalSystem G n)
    (x : Vert → Fin n → ℚ) (hx : L.Parallel x)
    (b : Vert) (w : G.Walk b b) :
    L.holonomy b w (x b) = x b := by
  simpa only [holonomy] using (parallel_path L x hx w).symm

/-- Vectors fixed by every closed-walk holonomy at a base vertex. -/
def fixedAllHolonomies (L : GraphLocalSystem G n) (b : Vert) :
    Submodule ℚ (Fin n → ℚ) where
  carrier := {z | ∀ w : G.Walk b b, L.holonomy b w z = z}
  zero_mem' := by intro w; simp
  add_mem' := by
    intro x y hx hy w
    simp [hx w, hy w]
  smul_mem' := by
    intro c x hx w
    simp [hx w]

/-- A connected graph is supplied as a chosen D2-D7 walk from the base
to each vertex. This is equivalent to connectedness of the underlying
undirected multigraph, including parallel edges. -/
def baseEvaluation (L : GraphLocalSystem G n) (b : Vert) :
    L.H0 →ₗ[ℚ] L.fixedAllHolonomies b where
  toFun x := ⟨x.1 b, by
    intro w
    exact parallel_fixed_all_holonomies L x.1 (by
      intro e
      have hx := x.2
      change L.delta x.1 = 0 at hx
      have he := congrArg (fun f : Edge → Fin n → ℚ => f e) hx
      change x.1 (G.target e) - L.transport e (x.1 (G.source e)) = 0 at he
      exact sub_eq_zero.mp he) b w⟩
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

/-- T3.1, full-loop form: on a connected D2-D7 graph, evaluation is a
linear equivalence with the vectors fixed by every closed walk. -/
noncomputable def H0EquivFixedAll (L : GraphLocalSystem G n) (b : Vert)
    (paths : ∀ v : Vert, G.Walk b v) :
    L.H0 ≃ₗ[ℚ] L.fixedAllHolonomies b := by
  classical
  let ev := L.baseEvaluation b
  apply LinearEquiv.ofBijective ev
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext v
    have hx : L.Parallel x.1 := by
      intro e
      have he := congrArg (fun f : Edge → Fin n → ℚ => f e) x.2
      exact sub_eq_zero.mp he
    have hy : L.Parallel y.1 := by
      intro e
      have he := congrArg (fun f : Edge → Fin n → ℚ => f e) y.2
      exact sub_eq_zero.mp he
    have hb : x.1 b = y.1 b := congrArg Subtype.val hxy
    calc
      x.1 v = L.pathTransport (paths v) (x.1 b) := parallel_path L x.1 hx _
      _ = L.pathTransport (paths v) (y.1 b) := by rw [hb]
      _ = y.1 v := (parallel_path L y.1 hy _).symm
  · intro z
    let x : Vert → Fin n → ℚ := fun v => L.pathTransport (paths v) z.1
    have hx : L.Parallel x := by
      intro e
      let s : G.Walk (G.source e) (G.target e) :=
        .snoc (.nil _) e true rfl
      let loop : G.Walk b b :=
        (paths (G.source e)).append (s.append (paths (G.target e)).reverse)
      have hfix := z.2 loop
      rw [holonomy, pathTransport_append, pathTransport_append,
        pathTransport_reverse] at hfix
      have hs : L.pathTransport s = L.transport e := by
        simp [s, pathTransport, stepTransport]
      rw [hs] at hfix
      have hmove := congrArg (L.pathTransport (paths (G.target e))) hfix
      simpa [x, LinearEquiv.trans_apply] using hmove.symm
    have hker : x ∈ L.delta.ker := by
      change L.delta x = 0
      funext e
      change x (G.target e) - L.transport e (x (G.source e)) = 0
      exact sub_eq_zero.mpr (hx e)
    refine ⟨⟨x, hker⟩, ?_⟩
    apply Subtype.ext
    change x b = z.1
    have hpath := z.2 ((paths b).append (.nil b))
    have hbase : L.pathTransport (paths b) z.1 = z.1 := by
      simpa [holonomy, pathTransport_append, pathTransport] using hpath
    exact hbase

end GraphLocalSystem
end AccessRank
