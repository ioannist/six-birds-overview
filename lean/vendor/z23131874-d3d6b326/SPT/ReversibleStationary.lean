import SPT.AffinityKernel
import SPT.MarkovPath
import Mathlib.Tactic.FieldSimp

namespace SPT

universe u
variable {Z : Type u}

/-- A finite harmonic function on a symmetric nonnegative conductance network
    is constant across every positive-conductance edge. The energy identity is
    derived from the harmonic equations; no uniqueness theorem is assumed. -/
theorem harmonic_symmetric_constant_on_edges [Fintype Z]
    (c : Z → Z → ℝ) (h : Z → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hh : ∀ i, (∑ j, c i j * (h i - h j)) = 0)
    (i j : Z) (hij : 0 < c i j) : h i = h j := by
  have he : (∑ x, ∑ y, c x y * (h x - h y)^2) = 0 := by
    calc
      (∑ x, ∑ y, c x y * (h x - h y)^2) =
          (∑ x, ∑ y, (h x * (c x y * (h x - h y)) +
            h y * (c y x * (h y - h x)))) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← hs x y]
        ring
      _ = (∑ x, ∑ y, h x * (c x y * (h x - h y))) +
          (∑ x, ∑ y, h y * (c y x * (h y - h x))) := by
        simp_rw [Finset.sum_add_distrib]
      _ = (∑ x, ∑ y, h x * (c x y * (h x - h y))) +
          (∑ y, ∑ x, h y * (c y x * (h y - h x))) := by
        rw [Finset.sum_comm (f := fun x y => h y * (c y x * (h y - h x)))]
      _ = 0 := by
        simp_rw [← Finset.mul_sum, hh, mul_zero, Finset.sum_const_zero, zero_add]
  have hnon (x y : Z) : 0 ≤ c x y * (h x - h y)^2 := mul_nonneg (hc x y) (sq_nonneg _)
  have hrows := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg (fun y _ => hnon x y))).mp he
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnon i y)).mp
    (hrows i (Finset.mem_univ i))
  have hsq := (mul_eq_zero.mp (hterms j (Finset.mem_univ j))).resolve_left hij.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Once a finite stochastic kernel has positive reversible weights, EVERY
    stationary weight vector is detailed-balanced. Zero component mass and
    disconnected support are permitted. Signed stationarity is also algebraic. -/
theorem stationary_detailedBalance_of_positive_reversible [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (w u : Z → ℝ)
    (hw : ∀ i, 0 < w i) (hDB : DetailedBalance w P) (hu : StationaryWeights u P) :
    DetailedBalance u P := by
  let c : Z → Z → ℝ := fun i j => w i * P i j
  let h : Z → ℝ := fun i => u i / w i
  have hc : ∀ i j, 0 ≤ c i j := fun i j => mul_nonneg (hw i).le (hP.1 i j)
  have hs : ∀ i j, c i j = c j i := hDB
  have hrow (i : Z) : (∑ j, c i j) = w i := by
    change (∑ j, w i * P i j) = w i
    rw [← Finset.mul_sum, hP.2 i, mul_one]
  have hin (i : Z) : (∑ j, c i j * h j) = u i := by
    calc
      (∑ j, c i j * h j) = ∑ j, u j * P j i := by
        apply Finset.sum_congr rfl
        intro j _
        change (w i * P i j) * (u j / w j) = u j * P j i
        rw [hDB i j]
        field_simp [(hw j).ne']
      _ = u i := hu i
  have hh : ∀ i, (∑ j, c i j * (h i - h j)) = 0 := by
    intro i
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hout : (∑ j, c i j * h i) = u i := by
      rw [← Finset.sum_mul, hrow]
      dsimp [h]
      field_simp [(hw i).ne']
    rw [hout, hin, sub_self]
  intro i j
  by_cases hij : P i j = 0
  · have hji : P j i = 0 := by
      have heq := hDB i j
      rw [hij, mul_zero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (hw j).ne'
    rw [hij, hji, mul_zero, mul_zero]
  · have hpij : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm hij)
    have heq := harmonic_symmetric_constant_on_edges c h hc hs hh i j (mul_pos (hw i) hpij)
    calc
      u i * P i j = h i * c i j := by dsimp [h, c]; field_simp [(hw i).ne']
      _ = h j * c j i := by rw [heq, hs i j]
      _ = u j * P j i := by dsimp [h, c]; field_simp [(hw j).ne']

/-- Vanishing affinities force zero arrow at EVERY stationary initialization,
    even if a component is assigned zero mass. Positivity is only needed for a
    converse that purports to see every component. -/
theorem closed_log_walks_stationary_detailedBalance [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P)
    (hz : ClosedWalksZero (affinitySupportGraph P) (logAffinity P))
    (π : Z → ℝ) (hπ : StationaryWeights π P) : DetailedBalance π P := by
  obtain ⟨w, hw, hDB⟩ := (closed_log_walks_iff_positive_detailedBalance P hP.1 hb).mp hz
  exact stationary_detailedBalance_of_positive_reversible P hP w π hw hDB hπ

theorem closed_log_walks_stationary_arrow_zero [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P)
    (hz : ClosedWalksZero (affinitySupportGraph P) (logAffinity P))
    (π : Z → ℝ) (hπ : StationaryWeights π P) (hπnonneg : ∀ i, 0 ≤ π i) (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight π P T) = 0 :=
  detailedBalance_pathArrow_zero π P hπnonneg hP
    (closed_log_walks_stationary_detailedBalance P hP hb hz π hπ) T

/-- Exact global equivalence requires positive stationary mass in every state;
    a zero-mass driven component cannot be inferred from its initialized audit. -/
theorem positive_stationary_zero_arrow_iff_closed_log_walks [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P)
    (π : Z → ℝ) (hπ : StationaryWeights π P) (hπpos : ∀ i, 0 < π i) :
    finitePathArrow 2 (markovPathWeight π P 1) = 0 ↔
      ClosedWalksZero (affinitySupportGraph P) (logAffinity P) := by
  rw [one_step_pathArrow_zero_iff π P (fun i => (hπpos i).le) hP]
  constructor
  · intro hDB
    exact edgeExact_closedWalksZero (positive_detailedBalance_edgeExact P π hπpos hDB)
  · intro hz
    exact closed_log_walks_stationary_detailedBalance P hP hb hz π hπ

/-- Any stationary nonzero path arrow requires a genuinely nonzero closed
    affinity walk. This necessity does not require full-support initialization. -/
theorem nonzero_stationary_arrow_requires_affinity_walk [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P)
    (π : Z → ℝ) (hπ : StationaryWeights π P) (hπnonneg : ∀ i, 0 ≤ π i) (T : ℕ)
    (harrow : finitePathArrow (T + 1) (markovPathWeight π P T) ≠ 0) :
    ∃ x, ∃ p : (affinitySupportGraph P).Walk x x, walkAffinity (logAffinity P) p ≠ 0 := by
  classical
  have hn : ¬ ClosedWalksZero (affinitySupportGraph P) (logAffinity P) := by
    intro hz
    exact harrow (closed_log_walks_stationary_arrow_zero P hP hb hz π hπ hπnonneg T)
  simpa only [ClosedWalksZero, not_forall] using hn

/-- With positive mass everywhere, the global zero-arrow criterion over ALL
    horizons is precisely vanishing closed affinities of the actual kernel. -/
theorem positive_stationary_all_arrows_zero_iff [Fintype Z]
    (P : Matrix Z Z ℝ) (hP : Stochastic P) (hb : BidirectedSupport P)
    (π : Z → ℝ) (hπ : StationaryWeights π P) (hπpos : ∀ i, 0 < π i) :
    (∀ T, finitePathArrow (T + 1) (markovPathWeight π P T) = 0) ↔
      ClosedWalksZero (affinitySupportGraph P) (logAffinity P) := by
  constructor
  · intro hz
    exact (positive_stationary_zero_arrow_iff_closed_log_walks P hP hb π hπ hπpos).mp (hz 1)
  · intro hz T
    exact closed_log_walks_stationary_arrow_zero P hP hb hz π hπ (fun i => (hπpos i).le) T

end SPT
