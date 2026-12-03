import AccessRank.General.CycleCriterion
import C2.Clocks.Solver
import Mathlib.Tactic

namespace AccessRank.General

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Encode C2's finite list of weighted edges as D2's finite oriented
multigraph, retaining duplicate list entries as distinct geometric edges. -/
def c2Graph (g : List (C2.Clocks.Edge V)) :
    OrientedGraph V (Fin g.length) where
  source e := (g.get e).src
  target e := (g.get e).dst

/-- J5's additive clocks are the rank-one D2 local system with every
transport equal to the identity. -/
def c2LocalSystem (g : List (C2.Clocks.Edge V)) :
    GraphLocalSystem (c2Graph g) 1 where
  transport _ := LinearEquiv.refl ℚ _

/-- The D2 datum is C2's edge weight at the unique rank-one coordinate. -/
def c2Datum (g : List (C2.Clocks.Edge V)) :
    Fin g.length → Fin 1 → ℚ :=
  fun e _ => (g.get e).weight

/-- The exact potential/equations bridge in the declared orientation. -/
theorem c2_solvable_iff_equations (g : List (C2.Clocks.Edge V)) :
    (c2LocalSystem g).Solvable (c2Datum g) ↔
      ∃ p : V → ℚ, C2.Clocks.Equations g p := by
  constructor
  · rintro ⟨x, hx⟩
    let p : V → ℚ := fun v => x v 0
    refine ⟨p, ?_⟩
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have hi := congrArg (fun f : Fin g.length → Fin 1 → ℚ => f i 0) hx
    change x (g.get i).dst 0 - x (g.get i).src 0 = (g.get i).weight at hi
    change x (g.get i).dst 0 = x (g.get i).src 0 + (g.get i).weight
    linear_combination hi
  · rintro ⟨p, hp⟩
    let x : V → Fin 1 → ℚ := fun v _ => p v
    refine ⟨x, ?_⟩
    funext i j
    have he := hp (g.get i) (List.get_mem g i)
    fin_cases j
    change p (g.get i).dst - p (g.get i).src = (g.get i).weight
    linear_combination he

/-- The imported C2 result is retained only as an independent cross-check. -/
theorem c2_cycle_criterion_crosscheck (g : List (C2.Clocks.Edge V)) :
    (c2LocalSystem g).Solvable (c2Datum g) ↔
      ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0 := by
  rw [c2_solvable_iff_equations]
  exact C2.Clocks.C2_T2_cycle_criterion g

/-- Convert a D2 edge traversal to C2's signed comparison step. -/
def c2Step (g : List (C2.Clocks.Edge V)) (e : Fin g.length)
    (forward : Bool) :
    C2.Clocks.Step g ((c2Graph g).stepSource e forward)
      ((c2Graph g).stepTarget e forward) := by
  cases forward with
  | true => exact .forward (g.get e) (List.get_mem g e)
  | false => exact .backward (g.get e) (List.get_mem g e)

/-- Every encoded D2 walk has the same ordered signed weight as a C2 walk. -/
def c2Walk (g : List (C2.Clocks.Edge V)) :
    {a b : V} → (c2Graph g).Walk a b → C2.Clocks.Walk g a b
  | _, _, .nil a => .nil a
  | _, _, .snoc w e forward joined =>
      (c2Walk g w).append (C2.Clocks.Walk.single (joined ▸ c2Step g e forward))

private theorem c2Walk_step_weight (g : List (C2.Clocks.Edge V))
    (e : Fin g.length) (forward : Bool) :
    (c2Step g e forward).weight =
      if forward then (g.get e).weight else -(g.get e).weight := by
  cases forward <;> rfl

private theorem c2Walk_snoc_weight (g : List (C2.Clocks.Edge V))
    {a b : V} (w : (c2Graph g).Walk a b) (e : Fin g.length)
    (forward : Bool) (joined : (c2Graph g).stepSource e forward = b) :
    (c2Walk g (.snoc w e forward joined)).weight =
      (c2Walk g w).weight +
        (if forward then (g.get e).weight else -(g.get e).weight) := by
  cases joined
  simp [c2Walk, C2.Clocks.Walk.weight_append, C2.Clocks.Walk.single,
    C2.Clocks.Walk.weight, c2Walk_step_weight]

private theorem c2Walk_cast_weight (g : List (C2.Clocks.Edge V))
    {a c d : V} (h : c = d) (w : (c2Graph g).Walk a c) :
    (c2Walk g (h ▸ w)).weight = (c2Walk g w).weight := by
  cases h
  rfl

private theorem c2_pathWeight_parent (g : List (C2.Clocks.Edge V))
    (b : V) (T : (c2Graph g).RootedSpanningTree b)
    (v p : V) (e : Fin g.length) (forward : Bool)
    (hv : v ≠ b) (hp : T.parent v = some (p, e, forward)) :
    (c2Walk g (T.path v)).weight =
      (c2Walk g (T.path p)).weight +
        (if forward then (g.get e).weight else -(g.get e).weight) := by
  classical
  let q := Classical.choose (T.parent_tuple_exists v hv)
  have hq := Classical.choose_spec (T.parent_tuple_exists v hv)
  have hqeq : q = (p, e, forward) := Option.some.inj (hq.1.symm.trans hp)
  rw [OrientedGraph.RootedSpanningTree.path.eq_def]
  simp only [dif_neg hv]
  change (c2Walk g (hq.2.2.1 ▸ ((T.path q.1).snoc q.2.1 q.2.2 hq.2.1))).weight = _
  rw [c2Walk_cast_weight, c2Walk_snoc_weight]
  have hqp : q.1 = p := congrArg Prod.fst hqeq
  have hqe : q.2.1 = e := congrArg (fun x : V × Fin g.length × Bool => x.2.1) hqeq
  have hqd : q.2.2 = forward := congrArg (fun x : V × Fin g.length × Bool => x.2.2) hqeq
  rw [hqp, hqe, hqd]

/-- The direct C2 walk equation follows by telescoping each edge. -/
theorem c2_closed_weight_zero_of_solvable (g : List (C2.Clocks.Edge V))
    (h : (c2LocalSystem g).Solvable (c2Datum g)) :
    ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0 := by
  obtain ⟨p, hp⟩ := (c2_solvable_iff_equations g).mp h
  intro v w
  have ht := C2.Clocks.C2_T2_walk_telescope hp w
  linarith

theorem c2_pathTransport_refl (g : List (C2.Clocks.Edge V))
    {a b : V} (w : (c2Graph g).Walk a b) :
    (c2LocalSystem g).pathTransport w = LinearEquiv.refl ℚ _ := by
  induction w with
  | nil => simp [GraphLocalSystem.pathTransport]
  | snoc w e forward joined ih =>
    simp only [GraphLocalSystem.pathTransport]
    rw [ih]
    cases forward <;>
      simp [GraphLocalSystem.stepTransport, c2LocalSystem]

theorem c2_fundamentalHolonomy_refl (g : List (C2.Clocks.Edge V))
    (b : V) (T : (c2Graph g).RootedSpanningTree b) (e : Fin g.length) :
    (c2LocalSystem g).fundamentalHolonomy T e = LinearEquiv.refl ℚ _ := by
  by_cases he : T.IsTreeEdge e
  · unfold GraphLocalSystem.fundamentalHolonomy
    rw [c2_pathTransport_refl, c2_pathTransport_refl]
    simp [c2LocalSystem]
  · apply LinearEquiv.ext
    intro z
    have hall : z ∈ (c2LocalSystem g).fixedAllHolonomies b := by
      intro w
      change (c2LocalSystem g).pathTransport w z = z
      rw [c2_pathTransport_refl]
      rfl
    have hfund := ((c2LocalSystem g).fixedAll_iff_fixedFundamental T z).mp hall
    exact hfund e he

/-- In the untwisted rank-one encoding, T3.5's affine tree shift is the
signed weight accumulated along the unique chosen tree path. -/
private theorem c2_treeShift_eq_pathWeight (g : List (C2.Clocks.Edge V))
    (b : V) (T : (c2Graph g).RootedSpanningTree b)
    (v : V) :
    (c2LocalSystem g).treeShift T (c2Datum g) v 0 =
      (c2Walk g (T.path v)).weight := by
  induction hd : T.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = b
    · subst v
      simp [GraphLocalSystem.treeShift_root, T.path_root,
        c2Walk, C2.Clocks.Walk.weight]
    · obtain ⟨p, e, forward, hp, _, _, hlt⟩ := T.parent_spec v hv
      have hparent := (c2LocalSystem g).treeShift_parent T (c2Datum g)
        v p e forward hv hp
      have hpath := c2_pathWeight_parent g b T v p e forward hv hp
      have hrec := ih (T.depth p) (by omega) p rfl
      have hs := congrArg (fun x : Fin 1 → ℚ => x 0) hparent
      rw [hpath, ← hrec]
      cases forward <;>
        simp [GraphLocalSystem.stepTransport, GraphLocalSystem.stepShift,
          c2LocalSystem, c2Datum] at hs ⊢ <;>
        linear_combination hs

/-- The fundamental C2 loop follows the tree to an edge's source, traverses
that edge, and returns along the reversed tree path. -/
noncomputable def c2FundamentalWalk (g : List (C2.Clocks.Edge V)) (b : V)
    (T : (c2Graph g).RootedSpanningTree b) (e : Fin g.length) :
    C2.Clocks.Walk g b b :=
  (c2Walk g (T.path ((c2Graph g).source e))).append
    ((C2.Clocks.Walk.single
      (C2.Clocks.Step.forward (g.get e) (List.get_mem g e))).append
      (c2Walk g (T.path ((c2Graph g).target e))).reverse)

/-- The scalar transported defect is exactly the weight of its fundamental
closed walk. This is the cycle-basis calculation needed by J5. -/
theorem c2_cycleSigma_eq_fundamental_weight
    (g : List (C2.Clocks.Edge V)) (b : V)
    (T : (c2Graph g).RootedSpanningTree b) (e : Fin g.length) :
    (c2LocalSystem g).cycleSigma T (c2Datum g) e 0 =
      (c2FundamentalWalk g b T e).weight := by
  have hs := c2_treeShift_eq_pathWeight g b T ((c2Graph g).source e)
  have ht := c2_treeShift_eq_pathWeight g b T ((c2Graph g).target e)
  simp only [GraphLocalSystem.cycleSigma, c2_pathTransport_refl,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  change (g.get e).weight -
    (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).dst 0 +
    (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).src 0 = _
  change (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).src 0 =
    (c2Walk g (T.path (g.get e).src)).weight at hs
  change (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).dst 0 =
    (c2Walk g (T.path (g.get e).dst)).weight at ht
  rw [hs, ht]
  simp [c2FundamentalWalk, C2.Clocks.Walk.weight_append,
    C2.Clocks.Walk.weight_reverse, C2.Clocks.Walk.single,
    C2.Clocks.Walk.weight, C2.Clocks.Step.weight]
  change (g.get e).weight - (c2Walk g (T.path (g.get e).dst)).weight +
      (c2Walk g (T.path (g.get e).src)).weight =
    (c2Walk g (T.path (g.get e).src)).weight +
      ((g.get e).weight + -(c2Walk g (T.path (g.get e).dst)).weight)
  ring

/-- A walk weight decomposes into its endpoint potential difference and the
sum of its edge residuals. With tree-path potential, each non-tree residual
is one fundamental-cycle defect. -/
def c2StepResidual (g : List (C2.Clocks.Edge V)) (p : V → ℚ)
    {a b : V} (s : C2.Clocks.Step g a b) : ℚ :=
  s.weight - (p b - p a)

def c2WalkResidualSum (g : List (C2.Clocks.Edge V)) (p : V → ℚ) :
    {a b : V} → C2.Clocks.Walk g a b → ℚ
  | _, _, .nil _ => 0
  | _, _, .cons s w => c2StepResidual g p s + c2WalkResidualSum g p w

theorem c2_walk_weight_decomposition (g : List (C2.Clocks.Edge V))
    (p : V → ℚ) {a b : V} (w : C2.Clocks.Walk g a b) :
    w.weight = p b - p a + c2WalkResidualSum g p w := by
  induction w with
  | nil => simp [C2.Clocks.Walk.weight, c2WalkResidualSum]
  | cons s w ih =>
    simp only [C2.Clocks.Walk.weight, c2WalkResidualSum,
      c2StepResidual]
    rw [ih]
    ring

/-- Each forward edge residual of the tree-path potential is its T3.5
fundamental defect; tree edges have zero residual. -/
theorem c2_edge_residual_eq_sigma (g : List (C2.Clocks.Edge V))
    (b : V) (T : (c2Graph g).RootedSpanningTree b)
    (e : Fin g.length) :
    c2StepResidual g
      (fun v => (c2LocalSystem g).treeShift T (c2Datum g) v 0)
      (C2.Clocks.Step.forward (g.get e) (List.get_mem g e)) =
      (c2LocalSystem g).cycleSigma T (c2Datum g) e 0 := by
  simp only [c2StepResidual, C2.Clocks.Step.weight,
    GraphLocalSystem.cycleSigma, c2_pathTransport_refl,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  change (g.get e).weight -
      ((c2LocalSystem g).treeShift T (c2Datum g) (g.get e).dst 0 -
        (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).src 0) =
      (g.get e).weight -
        (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).dst 0 +
        (c2LocalSystem g).treeShift T (c2Datum g) (g.get e).src 0
  ring

private theorem c2_step_residual_zero_of_sigma
    (g : List (C2.Clocks.Edge V)) (b : V)
    (T : (c2Graph g).RootedSpanningTree b)
    (hz : ∀ e, ¬T.IsTreeEdge e →
      (c2LocalSystem g).cycleSigma T (c2Datum g) e = 0)
    {a c : V} (s : C2.Clocks.Step g a c) :
    c2StepResidual g
      (fun v => (c2LocalSystem g).treeShift T (c2Datum g) v 0) s = 0 := by
  have hf (i : Fin g.length) :
      c2StepResidual g
        (fun v => (c2LocalSystem g).treeShift T (c2Datum g) v 0)
        (C2.Clocks.Step.forward (g.get i) (List.get_mem g i)) = 0 := by
    by_cases hi : T.IsTreeEdge i
    · have htree := (c2LocalSystem g).treeShift_tree_edge T (c2Datum g) i hi
      have hval := congrArg (fun x : Fin 1 → ℚ => x 0) htree
      change (c2LocalSystem g).treeShift T (c2Datum g) (g.get i).dst 0 -
        (c2LocalSystem g).treeShift T (c2Datum g) (g.get i).src 0 =
        (g.get i).weight at hval
      simp only [c2StepResidual, C2.Clocks.Step.weight]
      linarith
    · rw [c2_edge_residual_eq_sigma]
      have h := congrArg (fun x : Fin 1 → ℚ => x 0) (hz i hi)
      exact h
  cases s with
  | forward e he =>
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact hf i
  | backward e he =>
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have h := hf i
    simp only [c2StepResidual, C2.Clocks.Step.weight] at h ⊢
    linarith

private theorem c2_walk_residual_zero_of_sigma
    (g : List (C2.Clocks.Edge V)) (b : V)
    (T : (c2Graph g).RootedSpanningTree b)
    (hz : ∀ e, ¬T.IsTreeEdge e →
      (c2LocalSystem g).cycleSigma T (c2Datum g) e = 0)
    {a c : V} (w : C2.Clocks.Walk g a c) :
    c2WalkResidualSum g
      (fun v => (c2LocalSystem g).treeShift T (c2Datum g) v 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [c2WalkResidualSum]
    rw [c2_step_residual_zero_of_sigma g b T hz s, ih, zero_add]

/-- J5 in the exact T3.5 language: for a connected C2 graph, the
non-tree transported defects vanish exactly when every C2 closed-walk
weight vanishes. The common base variable disappears because every
rank-one transport and fundamental holonomy is the identity. -/
theorem c2_cycleSigma_zero_iff_closed_walk_zero
    (g : List (C2.Clocks.Edge V)) (b : V)
    (hc : (c2Graph g).WalkConnected b) :
    (∀ e, ¬((c2Graph g).rootedSpanningTreeOfConnected b hc).IsTreeEdge e →
      (c2LocalSystem g).cycleSigma
        ((c2Graph g).rootedSpanningTreeOfConnected b hc) (c2Datum g) e = 0) ↔
      ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0 := by
  let T := (c2Graph g).rootedSpanningTreeOfConnected b hc
  constructor
  · intro hz
    intro v w
    have hdecomp := c2_walk_weight_decomposition g
      (fun u => (c2LocalSystem g).treeShift T (c2Datum g) u 0) w
    have hres := c2_walk_residual_zero_of_sigma g b T hz w
    simpa [hres] using hdecomp
  · intro hclosed
    intro e he
    apply funext
    intro i
    fin_cases i
    change (c2LocalSystem g).cycleSigma T (c2Datum g) e 0 = 0
    rw [c2_cycleSigma_eq_fundamental_weight]
    exact hclosed b (c2FundamentalWalk g b T e)

/-- On a connected encoded graph, C2's criterion follows from T3.5:
the common-base equation has zero left side, and fundamental defects are
exactly the fundamental closed-walk weights. -/
theorem c2_cycle_criterion_connected (g : List (C2.Clocks.Edge V))
    (b : V) (hc : (c2Graph g).WalkConnected b) :
    (c2LocalSystem g).Solvable (c2Datum g) ↔
      ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0 := by
  let T := (c2Graph g).rootedSpanningTreeOfConnected b hc
  rw [(c2LocalSystem g).solvable_iff_common_base_cycle_equations T (c2Datum g)]
  have hzero :
      (∃ z : Fin 1 → ℚ, ∀ e, ¬T.IsTreeEdge e →
        z - (c2LocalSystem g).fundamentalHolonomy T e z =
          (c2LocalSystem g).cycleSigma T (c2Datum g) e) ↔
      ∀ e, ¬T.IsTreeEdge e →
        (c2LocalSystem g).cycleSigma T (c2Datum g) e = 0 := by
    constructor
    · rintro ⟨z, hz⟩ e he
      have h := hz e he
      rw [c2_fundamentalHolonomy_refl] at h
      simpa using h.symm
    · intro hz
      refine ⟨0, ?_⟩
      intro e he
      rw [c2_fundamentalHolonomy_refl]
      simpa using (hz e he).symm
  exact hzero.trans (c2_cycleSigma_zero_iff_closed_walk_zero g b hc)

/-- C2 walk reachability is the component relation of the encoded graph. -/
def c2ComponentSetoid (g : List (C2.Clocks.Edge V)) : Setoid V where
  r a b := Nonempty (C2.Clocks.Walk g a b)
  iseqv := by
    constructor
    · intro a
      exact ⟨.nil a⟩
    · intro a b h
      obtain ⟨w⟩ := h
      exact ⟨w.reverse⟩
    · intro a b c hab hbc
      obtain ⟨w⟩ := hab
      obtain ⟨u⟩ := hbc
      exact ⟨w.append u⟩

/-- One fixed representative per connected component. -/
noncomputable def c2ComponentRoot (g : List (C2.Clocks.Edge V)) (v : V) : V :=
  Quotient.out (Quotient.mk (s := c2ComponentSetoid g) v)

private theorem c2_root_reaches (g : List (C2.Clocks.Edge V)) (v : V) :
    Nonempty (C2.Clocks.Walk g (c2ComponentRoot g v) v) := by
  change (c2ComponentSetoid g).r
    (Quotient.out (Quotient.mk (s := c2ComponentSetoid g) v)) v
  exact Quotient.mk_out v

private theorem c2_root_eq_of_walk (g : List (C2.Clocks.Edge V))
    {a b : V} (w : C2.Clocks.Walk g a b) :
    c2ComponentRoot g a = c2ComponentRoot g b := by
  unfold c2ComponentRoot
  exact congrArg Quotient.out (Quotient.sound ⟨w⟩)

/-- The potential chooses the signed weight of a path from the fixed root
of each component. Any two such choices differ by a closed walk. -/
noncomputable def c2PathPotential (g : List (C2.Clocks.Edge V)) (v : V) : ℚ :=
  (Classical.choice (c2_root_reaches g v)).weight

/-- Closed-walk vanishing makes the componentwise path potential satisfy
every edge equation. This handles disconnected C2 graphs as well. -/
theorem c2_equations_of_closed_weights (g : List (C2.Clocks.Edge V))
    (hclosed : ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0) :
    C2.Clocks.Equations g (c2PathPotential g) := by
  intro e he
  let ws := Classical.choice (c2_root_reaches g e.src)
  let wt := Classical.choice (c2_root_reaches g e.dst)
  let step : C2.Clocks.Step g e.src e.dst := .forward e he
  have hr : c2ComponentRoot g e.src = c2ComponentRoot g e.dst :=
    c2_root_eq_of_walk g (C2.Clocks.Walk.single step)
  let wt' : C2.Clocks.Walk g (c2ComponentRoot g e.src) e.dst := wt.resrc hr
  let loop : C2.Clocks.Walk g (c2ComponentRoot g e.src)
      (c2ComponentRoot g e.src) :=
    (ws.append (C2.Clocks.Walk.single step)).append wt'.reverse
  have hloop := hclosed _ loop
  change ((ws.append (C2.Clocks.Walk.single step)).append wt'.reverse).weight = 0
    at hloop
  rw [C2.Clocks.Walk.weight_append, C2.Clocks.Walk.weight_append,
    C2.Clocks.Walk.weight_reverse,
    C2.Clocks.Walk.weight_resrc] at hloop
  change ws.weight + (C2.Clocks.Walk.single step).weight + -wt.weight = 0 at hloop
  simp [C2.Clocks.Walk.single, C2.Clocks.Walk.weight,
    C2.Clocks.Step.weight, step] at hloop
  change wt.weight = ws.weight + e.weight
  linarith

/-- Full J5 statement, including disconnected graphs. On each connected
component the fundamental-cycle condition is T3.5, proved above; the root
construction joins those componentwise potentials into one C2 potential. -/
theorem c2_cycle_criterion_as_d2 (g : List (C2.Clocks.Edge V)) :
    (c2LocalSystem g).Solvable (c2Datum g) ↔
      ∀ v (w : C2.Clocks.Walk g v v), w.weight = 0 := by
  by_cases hc : ∃ b, (c2Graph g).WalkConnected b
  · obtain ⟨b, hb⟩ := hc
    exact c2_cycle_criterion_connected g b hb
  · constructor
    · exact c2_closed_weight_zero_of_solvable g
    · intro hclosed
      exact (c2_solvable_iff_equations g).mpr
        ⟨c2PathPotential g, c2_equations_of_closed_weights g hclosed⟩

end AccessRank.General
