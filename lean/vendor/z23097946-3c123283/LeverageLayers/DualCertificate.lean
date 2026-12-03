import LeverageLayers.Imports
namespace LeverageLayers
open Matrix

/-- Coordinates of every algebraic linear functional, including m=0. -/
theorem dual_eq_dot {k : Type} [Field k] {m : ℕ}
    (φ : Module.Dual k (Fin m → k)) (v : Fin m → k) :
    φ v = (fun i => φ (Pi.single i 1)) ⬝ᵥ v := by
  have hv : (∑ i : Fin m, v i • (Pi.single i (1 : k) : Fin m → k)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    φ v = φ (∑ i : Fin m, v i • (Pi.single i (1 : k) : Fin m → k)) := congrArg φ hv.symm
    _ = (fun i => φ (Pi.single i 1)) ⬝ᵥ v := by
      simp [map_sum, dotProduct, mul_comm]

/-- The elementary forward direction, also used by the chessboard certificate. -/
theorem dual_vanishes_on_solution {k : Type} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (b χ : Fin m → k)
    (hχ : A.transpose.mulVec χ = 0) (w : Fin n → k) (hw : A.mulVec w = b) :
    χ ⬝ᵥ b = 0 := by
  rw [← hw, dotProduct_mulVec, ← mulVec_transpose, hχ, zero_dotProduct]

/-- L1-T10: Fredholm completeness over an arbitrary field, both directions. -/
theorem fredholm {k : Type} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (b : Fin m → k) :
    (∃ w, A.mulVec w = b) ↔ ∀ χ, A.transpose.mulVec χ = 0 → χ ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨w, hw⟩ χ hχ
    exact dual_vanishes_on_solution A b χ hχ w hw
  · intro h
    change b ∈ LinearMap.range A.mulVecLin
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ b).mp
    intro φ hφ
    let χ : Fin m → k := fun i => φ (Pi.single i 1)
    have hz : ∀ w : Fin n → k, χ ⬝ᵥ A.mulVec w = 0 := by
      intro w
      rw [← dual_eq_dot]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨w, rfl⟩
    have hχ : A.transpose.mulVec χ = 0 := by
      ext j
      have hj := hz (Pi.single j 1)
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single_one] at hj
      exact hj
    rw [dual_eq_dot]
    exact h χ hχ

/-- L1-W1 general certificate: it excludes all field-valued solutions. -/
theorem dual_certificate_no_solution {k : Type} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (χ : Fin m → k)
    (hχ : A.transpose.mulVec χ = 0) (hne : χ ⬝ᵥ (fun _ => 1) ≠ 0) :
    ¬∃ w, A.mulVec w = fun _ => 1 := by
  rintro ⟨w, hw⟩
  exact hne (dual_vanishes_on_solution A _ χ hχ w hw)

theorem dual_certificate_no_binary_solution {k : Type} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (χ : Fin m → k)
    (hχ : A.transpose.mulVec χ = 0) (hne : χ ⬝ᵥ (fun _ => 1) ≠ 0) :
    ¬∃ w, (∀ j, w j = 0 ∨ w j = 1) ∧ A.mulVec w = fun _ => 1 := by
  rintro ⟨w, _, hw⟩
  exact dual_certificate_no_solution A χ hχ hne ⟨w, hw⟩

namespace TwoTriangles
/-- Six edges, with endpoints (0,1),(1,2),(2,0),(3,4),(4,5),(5,3). -/
abbrev endpoints : Fin 6 → Fin 6 × Fin 6 := ![(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]
def incidence : Matrix (Fin 6) (Fin 6) ℚ :=
  fun v e => if v = (endpoints e).1 ∨ v = (endpoints e).2 then 1 else 0

theorem fractional_solution : incidence.mulVec (fun _ => 1/2) = (fun _ => 1) ∧
    (∀ e : Fin 6, (0 : ℚ) ≤ (fun _ : Fin 6 => 1/2) e) := by
  constructor
  · ext v; fin_cases v <;> norm_num [incidence, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.ext_iff]
  · intro e; norm_num

/-- A perfect matching is a chosen edge set with exactly one incident edge at each vertex. -/
abbrev PerfectMatching (chosen : Fin 6 → Bool) : Prop :=
  ∀ v : Fin 6, (∑ e : Fin 6, if chosen e && decide (v = (endpoints e).1 ∨ v = (endpoints e).2)
    then (1 : ℕ) else 0) = 1

theorem no_perfect_matching : ¬∃ chosen : Fin 6 → Bool, PerfectMatching chosen := by decide

/-- Each triangle separately has no perfect matching; the second is a relabeling. -/
theorem triangle_no_perfect_matching : ¬∃ chosen : Fin 3 → Bool,
    ∀ v : Fin 3, (∑ e : Fin 3, if chosen e && decide (v = e ∨ v = e + 1)
      then (1 : ℕ) else 0) = 1 := by decide
open SimpleGraph
set_option maxHeartbeats 2000000

def graph : SimpleGraph (Fin 6) where
  Adj v w := v ≠ w ∧ v.val / 3 = w.val / 3
  symm := by intro v w h; exact ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun v h => h.1 rfl⟩
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem graph_edges : ∀ v w : Fin 6, graph.Adj v w ↔
    ∃ e : Fin 6, endpoints e = (v,w) ∨ endpoints e = (w,v) := by decide

theorem reachable_iff (v w : Fin 6) : graph.Reachable v w ↔ v.val / 3 = w.val / 3 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h p ih => exact h.2.trans ih
  · intro h
    by_cases he : v = w
    · subst w; exact Reachable.rfl
    · exact Adj.reachable ⟨he, h⟩

theorem component_support_zero : (graph.connectedComponentMk 0).supp = ({0,1,2} : Set (Fin 6)) := by
  ext v
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_iff]
  fin_cases v <;> simp

theorem component_support_three : (graph.connectedComponentMk 3).supp = ({3,4,5} : Set (Fin 6)) := by
  ext v
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_iff]
  fin_cases v <;> simp

theorem components_exact (c : graph.ConnectedComponent) :
    c = graph.connectedComponentMk 0 ∨ c = graph.connectedComponentMk 3 := by
  refine c.ind ?_
  intro v
  fin_cases v
  all_goals first
    | left; apply ConnectedComponent.eq.mpr; apply (reachable_iff _ _).mpr; decide
    | right; apply ConnectedComponent.eq.mpr; apply (reachable_iff _ _).mpr; decide

theorem components_distinct : graph.connectedComponentMk 0 ≠ graph.connectedComponentMk 3 := by
  intro h
  have := (reachable_iff 0 3).mp (ConnectedComponent.eq.mp h)
  norm_num at this

theorem each_component_three (c : graph.ConnectedComponent) : c.supp.ncard = 3 := by
  rcases components_exact c with rfl | rfl <;>
    simp [component_support_zero, component_support_three]

theorem odd_components : graph.oddComponents =
    {graph.connectedComponentMk 0, graph.connectedComponentMk 3} := by
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _; exact components_exact c
  · intro _; change Odd c.supp.ncard; rw [each_component_three]; decide

theorem two_odd_components : graph.oddComponents.ncard = 2 := by
  classical
  rw [odd_components]
  exact Set.ncard_pair components_distinct

/-- Isomorphism invariance, used to handle mathlib's subtype after deleting ∅. -/
theorem odd_count_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard := by
  have hc (c : G.ConnectedComponent) :
      c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard :=
    Nat.card_congr (ConnectedComponent.isoEquivSupp e c)
  let oe : Equiv {c : G.ConnectedComponent // c ∈ G.oddComponents}
      {c : H.ConnectedComponent // c ∈ H.oddComponents} :=
    e.connectedComponentEquiv.subtypeEquiv (fun c => by
      change Odd c.supp.ncard ↔ Odd (e.connectedComponentEquiv c).supp.ncard
      rw [hc])
  exact Nat.card_congr oe

theorem tutte_empty : graph.IsTutteViolator ∅ := by
  rw [IsTutteViolator, Subgraph.deleteVerts_empty, Set.ncard_empty,
    odd_count_iso (Subgraph.topIso), two_odd_components]
  decide

/-- Each of the two actual components, identified by its three incident edges. -/
def TriangleMatching (i : Fin 2) (chosen : Fin 3 → Bool) : Prop :=
  ∀ v : Fin 3, (∑ e : Fin 3, if chosen e && decide
    ((endpoints ⟨3*i.val+e.val, by omega⟩).1.val = 3*i.val+v.val ∨
     (endpoints ⟨3*i.val+e.val, by omega⟩).2.val = 3*i.val+v.val)
    then (1 : ℕ) else 0) = 1
instance (i) (chosen) : Decidable (TriangleMatching i chosen) :=
  inferInstanceAs (Decidable (∀ _v : Fin 3, _))

theorem first_triangle_no_matching : ¬∃ chosen, TriangleMatching 0 chosen := by decide
theorem second_triangle_no_matching : ¬∃ chosen, TriangleMatching 1 chosen := by decide
end TwoTriangles
end LeverageLayers
