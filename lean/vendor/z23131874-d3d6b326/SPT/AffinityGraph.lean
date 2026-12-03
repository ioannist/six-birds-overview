import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SPT

universe u
variable {Z : Type u}

/-- Additive affinity integrated along an actual graph walk. -/
def walkAffinity {G : SimpleGraph Z} (a : Z → Z → ℝ) {x y : Z} : G.Walk x y → ℝ
  | .nil => 0
  | .cons (u := u) (v := v) _ p => a u v + walkAffinity a p

/-- Antisymmetry is required only on the admitted edges. -/
def EdgeAntisymmetric (G : SimpleGraph Z) (a : Z → Z → ℝ) : Prop :=
  ∀ x y, G.Adj x y → a y x = -a x y

def EdgeExact (G : SimpleGraph Z) (a : Z → Z → ℝ) : Prop :=
  ∃ φ : Z → ℝ, ∀ x y, G.Adj x y → a x y = φ y - φ x

def ClosedWalksZero (G : SimpleGraph Z) (a : Z → Z → ℝ) : Prop :=
  ∀ x (p : G.Walk x x), walkAffinity a p = 0

theorem walkAffinity_append {G : SimpleGraph Z} (a : Z → Z → ℝ)
    {x y z : Z} (p : G.Walk x y) (q : G.Walk y z) :
    walkAffinity a (p.append q) = walkAffinity a p + walkAffinity a q := by
  induction p with
  | nil => simp [walkAffinity]
  | cons h p ih => simp [walkAffinity, ih, add_assoc]

theorem walkAffinity_reverse {G : SimpleGraph Z} (a : Z → Z → ℝ)
    (ha : EdgeAntisymmetric G a) {x y : Z} (p : G.Walk x y) :
    walkAffinity a p.reverse = -walkAffinity a p := by
  induction p with
  | nil => simp [walkAffinity]
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkAffinity_append, ih]
    simp only [walkAffinity, add_zero, ha x y h]
    linarith

theorem walkAffinity_copy {G : SimpleGraph Z} (a : Z → Z → ℝ)
    {x y x' y' : Z} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    walkAffinity a (p.copy hx hy) = walkAffinity a p := by
  subst x'
  subst y'
  rfl

theorem walkAffinity_of_potential {G : SimpleGraph Z} (a : Z → Z → ℝ)
    (φ : Z → ℝ) (ha : ∀ x y, G.Adj x y → a x y = φ y - φ x)
    {x y : Z} (p : G.Walk x y) : walkAffinity a p = φ y - φ x := by
  induction p with
  | nil => simp [walkAffinity]
  | cons h p ih =>
    rw [walkAffinity, ha _ _ h, ih]
    linarith

theorem edgeExact_closedWalksZero {G : SimpleGraph Z} {a : Z → Z → ℝ}
    (he : EdgeExact G a) : ClosedWalksZero G a := by
  rcases he with ⟨φ, hφ⟩
  intro x p
  rw [walkAffinity_of_potential a φ hφ p, sub_self]

theorem closedWalksZero_path_independent {G : SimpleGraph Z} (a : Z → Z → ℝ)
    (ha : EdgeAntisymmetric G a) (hz : ClosedWalksZero G a)
    {x y : Z} (p q : G.Walk x y) : walkAffinity a p = walkAffinity a q := by
  have h := hz x (p.append q.reverse)
  rw [walkAffinity_append, walkAffinity_reverse a ha] at h
  linarith

/-- A component-dependent root handles disconnected graphs and isolated vertices.
    Classical choice supplies a representative, not an assumed affinity potential. -/
noncomputable def affinityRoot (G : SimpleGraph Z) (x : Z) : Z :=
  (G.connectedComponentMk x).out

theorem affinityRoot_reachable (G : SimpleGraph Z) (x : Z) :
    G.Reachable (affinityRoot G x) x :=
  SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk x).out_eq

theorem affinityRoot_eq_of_adj {G : SimpleGraph Z} {x y : Z} (h : G.Adj x y) :
    affinityRoot G x = affinityRoot G y := by
  unfold affinityRoot
  rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]

noncomputable def affinityRootWalk (G : SimpleGraph Z) (x : Z) :
    G.Walk (affinityRoot G x) x := (affinityRoot_reachable G x).some

noncomputable def affinityPotential (G : SimpleGraph Z) (a : Z → Z → ℝ) (x : Z) : ℝ :=
  walkAffinity a (affinityRootWalk G x)

/-- The potential is CONSTRUCTED from actual walks; vanishing closed integrals
    supplies path independence and returns every edge's affinity. -/
theorem affinityPotential_returns {G : SimpleGraph Z} (a : Z → Z → ℝ)
    (ha : EdgeAntisymmetric G a) (hz : ClosedWalksZero G a)
    (x y : Z) (h : G.Adj x y) : a x y = affinityPotential G a y - affinityPotential G a x := by
  let p : G.Walk (affinityRoot G y) x :=
    (affinityRootWalk G x).copy (affinityRoot_eq_of_adj h) rfl
  have hi : walkAffinity a p = affinityPotential G a x :=
    walkAffinity_copy a _ _ _
  have heq := closedWalksZero_path_independent a ha hz (p.append h.toWalk) (affinityRootWalk G y)
  rw [walkAffinity_append] at heq
  simp only [walkAffinity, add_zero] at heq
  change walkAffinity a p + a x y = affinityPotential G a y at heq
  rw [hi] at heq
  linarith

/-- Exactness iff every closed-walk integral vanishes, for arbitrary graphs.
    Finiteness and graph connectedness are not hidden hypotheses. -/
theorem edgeExact_iff_closedWalksZero {G : SimpleGraph Z} (a : Z → Z → ℝ)
    (ha : EdgeAntisymmetric G a) : EdgeExact G a ↔ ClosedWalksZero G a := by
  constructor
  · exact edgeExact_closedWalksZero
  · intro hz
    exact ⟨affinityPotential G a, affinityPotential_returns a ha hz⟩

end SPT
