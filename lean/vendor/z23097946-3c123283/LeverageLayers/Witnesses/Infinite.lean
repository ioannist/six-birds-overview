import LeverageLayers.Imports
namespace LeverageLayers.Failures
open Filter Set
open scoped Topology
noncomputable section

def progress (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
def escaping (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem progress_lt_one (n : ℕ) : progress n < 1 := by
  dsimp [progress]
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem progress_nonneg (n : ℕ) : 0 ≤ progress n := by
  dsimp [progress]
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

theorem progress_strictMono : StrictMono progress := by
  apply strictMono_nat_of_lt_succ
  intro n
  dsimp [progress]
  have h : 1 / (((n+1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    norm_num
  linarith

theorem progress_limit : Tendsto progress atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h

theorem progress_sup : IsLUB (Set.range progress) 1 := by
  refine ⟨?_, ?_⟩
  · rintro y ⟨n, rfl⟩; exact (progress_lt_one n).le
  · intro b hb
    exact le_of_tendsto progress_limit (Eventually.of_forall (fun n => hb (mem_range_self n)))

/-- FS6: strict monotonicity, boundedness, supremum, and nonattainment. -/
theorem fs6 : StrictMono progress ∧ (∀ n, progress n < 1) ∧
    IsLUB (Set.range progress) 1 ∧ ¬∃ n, progress n = 1 := by
  refine ⟨progress_strictMono, progress_lt_one, progress_sup, ?_⟩
  rintro ⟨n, hn⟩
  exact (ne_of_lt (progress_lt_one n)) hn

theorem escaping_mem (n : ℕ) : escaping n ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by dsimp [escaping]; positivity, ?_⟩
  dsimp [escaping]
  apply (div_lt_one (by positivity)).mpr
  have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem escaping_limit : Tendsto escaping atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  convert h.comp (tendsto_add_atTop_nat 1) using 1
  norm_num [Function.comp_def, Nat.cast_add, add_assoc]

/-- FS7: no subsequence can converge to a point of the open interval. -/
theorem fs7 : (∀ n, escaping n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto escaping atTop (𝓝 0) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ l ∈ Ioo (0 : ℝ) 1,
      ¬Tendsto (escaping ∘ φ) atTop (𝓝 l) := by
  refine ⟨escaping_mem, escaping_limit, ?_⟩
  intro φ hφ l hl h
  have heq := tendsto_nhds_unique (escaping_limit.comp hφ.tendsto_atTop) h
  linarith [hl.1]

/-- FS11: the supremum is exactly one for every natural exponent, including zero. -/
theorem powers_sup (n : ℕ) : IsLUB ((fun x : ℝ => x^n) '' Ico 0 1) 1 := by
  refine ⟨?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact pow_le_one₀ hx.1 hx.2.le
  · intro b hb
    have hp : Tendsto (fun j => (progress j)^n) atTop (𝓝 1) := by
      simpa using progress_limit.pow n
    apply le_of_tendsto hp
    exact Eventually.of_forall fun j => hb ⟨progress j, ⟨progress_nonneg j, progress_lt_one j⟩, rfl⟩

theorem powers_pointwise_zero (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => x^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2

theorem powers_sSup (n : ℕ) : sSup ((fun x : ℝ => x^n) '' Ico 0 1) = 1 :=
  (powers_sup n).csSup_eq ⟨0^n, 0, by norm_num, rfl⟩

theorem fs11 : (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n : ℕ => x^n) atTop (𝓝 0)) ∧
    ∀ n, sSup ((fun x : ℝ => x^n) '' Ico 0 1) = 1 ∧
      ¬sSup ((fun x : ℝ => x^n) '' Ico 0 1) ≤ 1/2 := by
  refine ⟨powers_pointwise_zero, ?_⟩
  intro n
  exact ⟨powers_sSup n, by rw [powers_sSup]; norm_num⟩

def powerLimit (x : ℝ) : ℝ := if x = 1 then 1 else 0

theorem powers_pointwise_limit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => x^n) atTop (𝓝 (powerLimit x)) := by
  by_cases h : x = 1
  · subst x; simpa only [powerLimit, if_pos rfl, one_pow] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · simpa [powerLimit, h] using powers_pointwise_zero x ⟨hx.1, lt_of_le_of_ne hx.2 h⟩

theorem powerLimit_discontinuous : ¬ContinuousOn powerLimit (Icc (0 : ℝ) 1) := by
  intro hc
  have hs : Tendsto progress atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨progress_limit, Eventually.of_forall (fun n => ⟨progress_nonneg n, (progress_lt_one n).le⟩)⟩
  have ht := (hc 1 (by norm_num)).tendsto.comp hs
  have hz : (powerLimit ∘ progress) = fun _ => (0 : ℝ) := by
    funext n
    simp [powerLimit, ne_of_lt (progress_lt_one n)]
  rw [hz] at ht
  have h := tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) ht
  norm_num [powerLimit] at h

/-- FS12: continuous polynomial approximants and an explicitly discontinuous pointwise limit. -/
theorem fs12 : (∀ n : ℕ, Continuous (fun x : ℝ => x^n)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => x^n) atTop (𝓝 (powerLimit x))) ∧
    ¬ContinuousOn powerLimit (Icc (0 : ℝ) 1) :=
  ⟨fun n => continuous_id.pow n, powers_pointwise_limit, powerLimit_discontinuous⟩
end
end LeverageLayers.Failures
