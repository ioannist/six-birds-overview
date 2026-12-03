import SPT.AffinityGraph
import SPT.Protocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace SPT

universe u
variable {Z : Type u}

/-- Full positive support is symmetric. A thresholded support conclusion is a
    different statement and must not replace this hypothesis. -/
def BidirectedSupport (P : Z → Z → ℝ) : Prop :=
  ∀ x y, 0 < P x y ↔ 0 < P y x

/-- The undirected support graph omits diagonal loops, whose affinity is zero. -/
def affinitySupportGraph (P : Z → Z → ℝ) : SimpleGraph Z where
  Adj x y := x ≠ y ∧ 0 < P x y ∧ 0 < P y x
  symm := by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by intro x h; exact h.1 rfl

noncomputable def logAffinity (P : Z → Z → ℝ) (x y : Z) : ℝ :=
  Real.log (P x y) - Real.log (P y x)

theorem logAffinity_antisymmetric (P : Z → Z → ℝ) :
    EdgeAntisymmetric (affinitySupportGraph P) (logAffinity P) := by
  intro x y _
  simp only [logAffinity]
  ring

/-- Positive edge ratios are the actual logarithms used by the numerical audit. -/
theorem logAffinity_eq_log_ratio (P : Z → Z → ℝ) {x y : Z}
    (h : (affinitySupportGraph P).Adj x y) :
    logAffinity P x y = Real.log (P x y / P y x) :=
  (Real.log_div h.2.1.ne' h.2.2.ne').symm

/-- An exact log-affinity potential constructs positive detailed-balance weights.
    Zero transitions are handled using full bidirected support. -/
theorem exp_potential_detailedBalance (P : Z → Z → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hb : BidirectedSupport P) (φ : Z → ℝ)
    (hφ : ∀ x y, (affinitySupportGraph P).Adj x y → logAffinity P x y = φ y - φ x) :
    DetailedBalance (fun x => Real.exp (φ x)) P := by
  intro x y
  by_cases hxy : x = y
  · subst y
    rfl
  by_cases hp : P x y = 0
  · have hrev : P y x = 0 := by
      by_contra hne
      have hpos := (hb x y).mpr (lt_of_le_of_ne (hP y x) (Ne.symm hne))
      rw [hp] at hpos
      exact (lt_irrefl 0) hpos
    rw [hp, hrev, mul_zero, mul_zero]
  · have hx : 0 < P x y := lt_of_le_of_ne (hP x y) (Ne.symm hp)
    have hy : 0 < P y x := (hb x y).mp hx
    have h := hφ x y ⟨hxy, hx, hy⟩
    have heq : φ x + Real.log (P x y) = φ y + Real.log (P y x) := by
      unfold logAffinity at h
      linarith
    have hexp := congrArg Real.exp heq
    simpa only [Real.exp_add, Real.exp_log hx, Real.exp_log hy] using hexp

/-- Detailed balance at positive weights returns a potential for the SAME
    kernel's edge ratios, rather than substituting a different stationary model. -/
theorem positive_detailedBalance_edgeExact (P : Z → Z → ℝ) (w : Z → ℝ)
    (hw : ∀ x, 0 < w x) (hDB : DetailedBalance w P) :
    EdgeExact (affinitySupportGraph P) (logAffinity P) := by
  refine ⟨fun x => Real.log (w x), ?_⟩
  intro x y h
  have heq := congrArg Real.log (hDB x y)
  rw [Real.log_mul (hw x).ne' h.2.1.ne', Real.log_mul (hw y).ne' h.2.2.ne'] at heq
  unfold logAffinity
  linarith

/-- Kolmogorov's criterion at the exact support level. The positive weights are
    derived from actual graph walks and exponentiation of their potential. -/
theorem closed_log_walks_iff_positive_detailedBalance (P : Z → Z → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hb : BidirectedSupport P) :
    ClosedWalksZero (affinitySupportGraph P) (logAffinity P) ↔
      ∃ w : Z → ℝ, (∀ x, 0 < w x) ∧ DetailedBalance w P := by
  constructor
  · intro hz
    let φ := affinityPotential (affinitySupportGraph P) (logAffinity P)
    refine ⟨fun x => Real.exp (φ x), fun x => Real.exp_pos _, ?_⟩
    apply exp_potential_detailedBalance P hP hb φ
    exact affinityPotential_returns (logAffinity P) (logAffinity_antisymmetric P) hz
  · rintro ⟨w, hw, hDB⟩
    exact edgeExact_closedWalksZero (positive_detailedBalance_edgeExact P w hw hDB)

/-- Stationarity is declared at a particular weight vector; it does not imply
    detailed balance without further mathematical information. -/
def StationaryWeights [Fintype Z] (w : Z → ℝ) (P : Matrix Z Z ℝ) : Prop :=
  ∀ j, (∑ i, w i * P i j) = w j

/-- Normalization preserves detailed balance, with its denominator exposed. -/
theorem normalize_detailedBalance (w : Z → ℝ) (P : Z → Z → ℝ) (c : ℝ)
    (hDB : DetailedBalance w P) : DetailedBalance (fun x => w x / c) P := by
  intro x y
  simpa only [div_mul_eq_mul_div] using congrArg (fun t : ℝ => t / c) (hDB x y)

/-- A finite inhabited stochastic source with vanishing affinities has an actual
    full-support normalized reversible stationary law. No such law is supplied. -/
theorem closed_log_walks_iff_reversible_probability [Fintype Z] [Nonempty Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P) :
    ClosedWalksZero (affinitySupportGraph P) (logAffinity P) ↔
      ∃ π : Z → ℝ, (∀ x, 0 < π x) ∧ (∑ x, π x) = 1 ∧
        DetailedBalance π P ∧ StationaryWeights π P := by
  constructor
  · intro hz
    obtain ⟨w, hw, hDB⟩ := (closed_log_walks_iff_positive_detailedBalance P hP.1 hb).mp hz
    have hsum : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
    let π : Z → ℝ := fun x => w x / (∑ z, w z)
    have hπDB : DetailedBalance π P := normalize_detailedBalance w P _ hDB
    refine ⟨π, fun x => div_pos (hw x) hsum, ?_, hπDB, ?_⟩
    · change (∑ x, w x / (∑ z, w z)) = 1
      rw [← Finset.sum_div, div_self hsum.ne']
    · exact detailedBalance_stationary hP hπDB
  · rintro ⟨π, hπ, _, hDB, _⟩
    exact (closed_log_walks_iff_positive_detailedBalance P hP.1 hb).mpr ⟨π, hπ, hDB⟩

end SPT
