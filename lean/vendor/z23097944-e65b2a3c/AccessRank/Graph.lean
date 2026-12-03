import AccessRank.Reconstruction

namespace AccessRank

universe u v

/-- D2-D7: a finite graph with one chosen orientation on each geometric edge.
The data contain one edge value, not a second independent reverse edge. -/
structure OrientedGraph (Vert : Type u) (Edge : Type v)
    [Fintype Vert] [Fintype Edge] where
  source : Edge → Vert
  target : Edge → Vert

namespace OrientedGraph

variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    (G : OrientedGraph Vert Edge)

/-- D2-D7: the start vertex when an edge is traversed with or against its
chosen orientation. -/
def stepSource (e : Edge) (forward : Bool) : Vert :=
  if forward then G.source e else G.target e

/-- D2-D7: the finish vertex of an oriented traversal. -/
def stepTarget (e : Edge) (forward : Bool) : Vert :=
  if forward then G.target e else G.source e

/-- D2-D7: composable walks may traverse a geometric edge in either
direction; a reverse step is explicitly marked `false`. -/
inductive Walk : Vert → Vert → Type (max u v)
  | nil (b : Vert) : Walk b b
  | snoc {a b : Vert} (w : Walk a b) (e : Edge) (forward : Bool)
      (joined : G.stepSource e forward = b) : Walk a (G.stepTarget e forward)

end OrientedGraph

/-- D2-D7: an invertible transport on each chosen edge of a finite graph. -/
structure GraphLocalSystem {Vert : Type u} {Edge : Type v}
    [Fintype Vert] [Fintype Edge] (G : OrientedGraph Vert Edge)
    (n : ℕ) where
  transport : Edge → ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))

namespace GraphLocalSystem

variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge} {n : ℕ}

/-- D2-D7: a reverse traversal applies the inverse transport. -/
def stepTransport (L : GraphLocalSystem G n) (e : Edge) (forward : Bool) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
  if forward then L.transport e else (L.transport e).symm

/-- D2-D7: path transport applies the first step first. For a walk with
steps `e₁, …, eₘ`, its map is `Tₑₘ ⋯ Tₑ₁`. -/
def pathTransport (L : GraphLocalSystem G n) : {a b : Vert} → G.Walk a b →
    ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
  | _, _, .nil _ => LinearEquiv.refl ℚ _
  | _, _, .snoc w e forward _ => (pathTransport L w).trans (L.stepTransport e forward)

/-- D2-D7: holonomy is path transport along a closed walk at a base vertex. -/
def holonomy (L : GraphLocalSystem G n) (b : Vert) (w : G.Walk b b) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := pathTransport L w

/-- D2-D7: a global parallel section satisfies the chosen-edge transport
equation at every edge. -/
def Parallel (L : GraphLocalSystem G n) (x : Vert → Fin n → ℚ) : Prop :=
  ∀ e, x (G.target e) = L.transport e (x (G.source e))

/-- D2-D7: the linear graph coboundary `x_t - T_e x_s`. -/
def delta (L : GraphLocalSystem G n) : (Vert → Fin n → ℚ) →ₗ[ℚ] (Edge → Fin n → ℚ) where
  toFun x e := x (G.target e) - L.transport e (x (G.source e))
  map_add' x y := by
    ext e i
    simp only [Pi.add_apply, map_add, Pi.sub_apply]
    abel
  map_smul' c x := by
    ext e i
    simp only [Pi.smul_apply, Pi.sub_apply, map_smul, smul_sub, RingHom.id_apply]

/-- D2-D7: degree-zero graph cohomology, the parallel-section space. -/
abbrev H0 (L : GraphLocalSystem G n) : Type _ := L.delta.ker

/-- D2-D7: degree-one graph cohomology, the cokernel of the graph defect. -/
abbrev H1 (L : GraphLocalSystem G n) : Type _ := (Edge → Fin n → ℚ) ⧸ L.delta.range

/-- D2-D7: a declared edge datum is solvable when it is in the graph
coboundary image. -/
def Solvable (L : GraphLocalSystem G n) (c : Edge → Fin n → ℚ) : Prop := c ∈ L.delta.range

end GraphLocalSystem

/-- D2-D8: a finite graph with a sign `+1` or `-1` on every chosen edge. -/
structure SignedProbeGraph {Vert : Type u} {Edge : Type v}
    [Fintype Vert] [Fintype Edge] (G : OrientedGraph Vert Edge) where
  sign : Edge → ℚ
  sign_pm : ∀ e, sign e = 1 ∨ sign e = -1

namespace SignedProbeGraph

variable {Vert : Type u} {Edge : Type v} [Fintype Vert] [Fintype Edge]
    {G : OrientedGraph Vert Edge}

/-- D2-D8: the signed edge probe `x_t - s_e x_s` on rational vertex states. -/
def probe (S : SignedProbeGraph G) (e : Edge) : Module.Dual ℚ (Vert → ℚ) where
  toFun x := x (G.target e) - S.sign e * x (G.source e)
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- D2-D8: the admitted family of signed edge probes. -/
def accessPresentation (S : SignedProbeGraph G) : LinearAccess (Vert → ℚ) where
  Probe := Edge
  probes := S.probe

/-- D2-D8: the product of edge signs along a walk. Reverse traversal has
the same sign because each sign is its own inverse. -/
def walkSign (S : SignedProbeGraph G) : {a b : Vert} → G.Walk a b → ℚ
  | _, _, .nil _ => 1
  | _, _, .snoc w e _ _ => S.sign e * walkSign S w

@[simp] theorem walkSign_nil (S : SignedProbeGraph G) (b : Vert) :
    S.walkSign (.nil b) = 1 := by simp [walkSign]

@[simp] theorem walkSign_snoc (S : SignedProbeGraph G) {a b : Vert}
    (w : G.Walk a b) (e : Edge) (forward : Bool)
    (joined : G.stepSource e forward = b) :
    S.walkSign (.snoc w e forward joined) = S.sign e * S.walkSign w := by
  simp [walkSign]

/-- D2-D8: the component reached from `b` by oriented or reversed steps. -/
def component (_S : SignedProbeGraph G) (b : Vert) : Set Vert :=
  {v | Nonempty (G.Walk b v)}

/-- D2-D8: a connected component is balanced when every closed walk based
there has sign product `+1`. -/
def BalancedAt (S : SignedProbeGraph G) (b : Vert) : Prop :=
  ∀ w : G.Walk b b, S.walkSign w = 1

/-- D2-D8: the number of distinct connected components, represented by
their vertex sets. -/
noncomputable def componentCount (S : SignedProbeGraph G) : ℕ := by
  classical
  exact (Finset.univ.image S.component).card

/-- D2-D8: the number of components with trivial sign holonomy. Balanced
vertices in one component yield the same component set, so image removes
duplicate representatives. -/
noncomputable def balancedComponentCount (S : SignedProbeGraph G) : ℕ := by
  classical
  exact ((Finset.univ.filter S.BalancedAt).image S.component).card

end SignedProbeGraph

end AccessRank
