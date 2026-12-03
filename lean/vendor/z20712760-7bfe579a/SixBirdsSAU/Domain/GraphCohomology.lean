import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import SixBirdsSAU.Framework

/-!
Graph cohomology over an arbitrary field. Chains use the algebraic dual of
cochains; their boundary is the dual of the potential coboundary. Periods are
the resulting evaluation pairing. The graph can have loops or parallel edges.
-/

namespace SixBirdsSAU.Domain.GraphCohomology

structure Graph (V : Type u) (E : Type v) where
  source : E → V
  target : E → V

variable {k : Type w} [Field k] {V : Type u} {E : Type v}

abbrev Potential (V : Type u) (k : Type w) := V → k
abbrev Cochain (E : Type v) (k : Type w) := E → k

def coboundary (G : Graph V E) : Potential V k →ₗ[k] Cochain E k where
  toFun φ e := φ (G.target e) - φ (G.source e)
  map_add' φ ψ := by
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' c φ := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

abbrev Obstruction (G : Graph V E) (k : Type w) [Field k] :=
  Cochain E k ⧸ LinearMap.range (coboundary (k := k) G)

def classOf (G : Graph V E) : Cochain E k →ₗ[k] Obstruction G k :=
  (LinearMap.range (coboundary (k := k) G)).mkQ

theorem class_zero_iff_exact (G : Graph V E) (a : Cochain E k) :
    classOf (k := k) G a = 0 ↔ ∃ φ, coboundary (k := k) G φ = a := by
  change (Submodule.Quotient.mk a : Obstruction G k) = 0 ↔ _
  constructor
  · intro zero
    exact LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero (LinearMap.range (coboundary (k := k) G))).mp zero)
  · rintro ⟨φ, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (coboundary (k := k) G))).mpr ⟨φ, rfl⟩

abbrev Cycle (G : Graph V E) (k : Type w) [Field k] :=
  LinearMap.ker (coboundary (k := k) G).dualMap

def period {G : Graph V E} (γ : Cycle G k) (a : Cochain E k) : k := γ.val a

theorem exact_zero_periods (G : Graph V E) (φ : Potential V k) (γ : Cycle G k) :
    period γ (coboundary (k := k) G φ) = 0 := by
  have h := congrArg (fun f : Module.Dual k (Potential V k) => f φ) γ.property
  exact h

theorem period_obstruction (G : Graph V E) (a : Cochain E k)
    (γ : Cycle G k) (nonzero : period γ a ≠ 0) :
    ¬ ∃ φ, coboundary (k := k) G φ = a := by
  rintro ⟨φ, rfl⟩
  exact nonzero (exact_zero_periods G φ γ)

theorem nonzero_class_has_period (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) : ∃ γ : Cycle G k, period γ a ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k nonzero
  let γ : Module.Dual k (Cochain E k) := f.comp (classOf (k := k) G)
  have closed : γ ∈ LinearMap.ker (coboundary (k := k) G).dualMap := by
    ext φ
    change f (classOf (k := k) G (coboundary (k := k) G φ)) = 0
    have hz : classOf (k := k) G (coboundary (k := k) G φ) = 0 :=
      (class_zero_iff_exact G _).mpr ⟨φ, rfl⟩
    rw [hz, map_zero]
  exact ⟨⟨γ, closed⟩, hf⟩

theorem periods_iff_exact (G : Graph V E) (a : Cochain E k) :
    (∀ γ : Cycle G k, period γ a = 0) ↔ ∃ φ, coboundary (k := k) G φ = a := by
  constructor
  · intro vanishes
    apply (class_zero_iff_exact G a).mp
    by_contra nonzero
    obtain ⟨γ, hγ⟩ := nonzero_class_has_period G a nonzero
    exact hγ (vanishes γ)
  · rintro ⟨φ, rfl⟩ γ
    exact exact_zero_periods G φ γ

theorem period_audit_decides (G : Graph V E) (a : Cochain E k) :
    a ∈ LinearMap.range (coboundary (k := k) G) ↔
      (fun γ : Cycle G k => period γ a) = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    funext γ
    exact exact_zero_periods G φ γ
  · intro vanishes
    exact (periods_iff_exact G a).mp (fun γ => congrFun vanishes γ)

theorem class_nonzero_iff_period (G : Graph V E) (a : Cochain E k) :
    classOf (k := k) G a ≠ 0 ↔ ∃ γ : Cycle G k, period γ a ≠ 0 := by
  constructor
  · exact nonzero_class_has_period G a
  · rintro ⟨γ, hγ⟩ zero
    exact period_obstruction G a γ hγ ((class_zero_iff_exact G a).mp zero)

/-- On a finite edge set, the dual pairing is the usual coefficient period. -/
theorem dual_as_edge_sum [Fintype E] (f : Module.Dual k (Cochain E k)) (a : Cochain E k) :
    f a = ∑ e, f (Pi.basisFun k E e) * a e := by
  have expand : (∑ e, a e • Pi.basisFun k E e) = a := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun k E).sum_repr a
  calc
    f a = f (∑ e, a e • Pi.basisFun k E e) := congrArg f expand.symm
    _ = ∑ e, f (Pi.basisFun k E e) * a e := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem cycle_period_is_edge_sum [Fintype E] (G : Graph V E)
    (γ : Cycle G k) (a : Cochain E k) :
    period γ a = ∑ e, γ.val (Pi.basisFun k E e) * a e :=
  dual_as_edge_sum γ.val a

/-- Testing the boundary at each vertex gives the standard net-flow condition. -/
theorem cycle_net_flow_zero [Fintype E] [Finite V] (G : Graph V E)
    (γ : Cycle G k) (v : V) :
    (∑ e, γ.val (Pi.basisFun k E e) *
      ((Pi.basisFun k V v) (G.target e) - (Pi.basisFun k V v) (G.source e))) = 0 := by
  change (∑ e, γ.val (Pi.basisFun k E e) *
    (coboundary (k := k) G (Pi.basisFun k V v)) e) = 0
  rw [← cycle_period_is_edge_sum G γ (coboundary (k := k) G (Pi.basisFun k V v))]
  exact exact_zero_periods G _ γ

theorem zero_net_flow_iff_cycle [Fintype E] [Fintype V] (G : Graph V E)
    (f : Module.Dual k (Cochain E k)) :
    f ∈ LinearMap.ker (coboundary (k := k) G).dualMap ↔
      ∀ v, (∑ e, f (Pi.basisFun k E e) *
        ((Pi.basisFun k V v) (G.target e) - (Pi.basisFun k V v) (G.source e))) = 0 := by
  constructor
  · intro closed v
    exact cycle_net_flow_zero G ⟨f, closed⟩ v
  · intro closed
    ext φ
    have onBasis : ∀ v, (coboundary (k := k) G).dualMap f (Pi.basisFun k V v) = 0 := by
      intro v
      change f (coboundary (k := k) G (Pi.basisFun k V v)) = 0
      rw [dual_as_edge_sum]
      exact closed v
    calc
      (coboundary (k := k) G).dualMap f φ =
        ∑ v, ((coboundary (k := k) G).dualMap f) (Pi.basisFun k V v) * φ v :=
          dual_as_edge_sum _ φ
      _ = 0 := by simp only [onBasis, zero_mul, Finset.sum_const_zero]

theorem strict_class_interface (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    Framework.Strict (fun _ : Cochain E k => ()) (classOf (k := k) G) := by
  refine ⟨0, a, rfl, ?_⟩
  simpa using nonzero.symm

theorem strict_nontrivial_ledger (G : Graph V E) [Nontrivial (Obstruction G k)] :
    Framework.Strict (fun _ : Cochain E k => ()) (classOf (k := k) G) := by
  obtain ⟨c, nonzero⟩ := exists_ne (0 : Obstruction G k)
  obtain ⟨a, ha⟩ := (LinearMap.range (coboundary (k := k) G)).mkQ_surjective c
  apply strict_class_interface G a
  simpa only [classOf, ha] using nonzero

theorem class_period_equivalence (G : Graph V E) (a : Cochain E k) :
    classOf (k := k) G a = 0 ↔ ∀ γ : Cycle G k, period γ a = 0 := by
  constructor
  · intro zero
    obtain ⟨φ, exactData⟩ := (class_zero_iff_exact G a).mp zero
    subst a
    exact exact_zero_periods G φ
  · intro vanishes
    exact (class_zero_iff_exact G a).mpr ((periods_iff_exact G a).mp vanishes)

theorem obstruction_profile (G : Graph V E) (a : Cochain E k) :
    (¬ (∃ φ, coboundary (k := k) G φ = a) ↔ classOf (k := k) G a ≠ 0) ∧
    (classOf (k := k) G a ≠ 0 ↔ ∃ γ : Cycle G k, period γ a ≠ 0) ∧
    (classOf (k := k) G a = 0 → ∃ φ, coboundary (k := k) G φ = a) := by
  exact ⟨(class_zero_iff_exact G a).not.symm, class_nonzero_iff_period G a,
    (class_zero_iff_exact G a).mp⟩

variable {Q : Type z} [AddCommGroup Q] [Module k Q]

theorem universal_obstruction_audit (G : Graph V E) (audit : Cochain E k →ₗ[k] Q)
    (killsExact : ∀ φ, audit (coboundary (k := k) G φ) = 0) :
    ∃! descended : Obstruction G k →ₗ[k] Q, descended.comp (classOf (k := k) G) = audit := by
  have killsRange : LinearMap.range (coboundary (k := k) G) ≤ LinearMap.ker audit := by
    rintro _ ⟨φ, rfl⟩
    exact killsExact φ
  refine ⟨(LinearMap.range (coboundary (k := k) G)).liftQ audit killsRange, ?_, ?_⟩
  · exact Submodule.liftQ_mkQ _ _ _
  · intro descended h
    apply Submodule.linearMap_qext
    exact h.trans (Submodule.liftQ_mkQ _ _ _).symm

end SixBirdsSAU.Domain.GraphCohomology
