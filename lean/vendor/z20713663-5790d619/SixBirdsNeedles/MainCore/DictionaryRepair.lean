import SixBirdsNeedles.MainCore.SelectionReadout

/-! A primitive frame bound on the initially hidden space supplies coverage
for every constructed greedy stage. No stagewise contraction is assumed. -/
noncomputable section
open Filter
open scoped InnerProduct InnerProductSpace Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {E G H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance DictionaryRepair_complete_E : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance DictionaryRepair_complete_G : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance DictionaryRepair_complete_H : CompleteSpace H := FiniteDimensional.complete ℝ H

omit [FiniteDimensional ℝ H] in
/-- The constructed extensions never forget previously native information. -/
theorem greedy_sequence_kernel_le_start (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) (n : ℕ) :
    (greedyNativeSequence D M s hs L₀ n).ker ≤ L₀.ker := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [greedyNativeSequence, greedyNativeStep, nativeExtension_kernel, ker_joint]
    exact inf_le_left.trans ih

omit [FiniteDimensional ℝ H] in
/-- Raw dictionary conditioning on initially hidden directions gives coverage
on every later target residual support. -/
theorem dictionary_coverage_of_frame (D : E →L[ℝ] G) (L L₀ : E →L[ℝ] E)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hker : L.ker ≤ L₀.ker)
    {c K : ℝ} (hK : 0 < K) (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2) :
    ∀ x ∈ (residualMap D L)†.range, (c / K) ^ 2 * ‖x‖ ^ 2 ≤
      ∑ i ∈ s, ‖(residualMap (M i) L).kerᗮ.starProjection x‖ ^ 2 := by
  apply coverage_of_probe_frame_bounds (residualMap D L) (fun i => residualMap (M i) L) s hK
  · intro i hi
    calc
      ‖residualMap (M i) L‖ ≤ ‖M i‖ * ‖L.ker.starProjection‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖M i‖ * 1 := mul_le_mul_of_nonneg_left L.ker.starProjection_norm_le (norm_nonneg _)
      _ ≤ K := by simpa using hupper i hi
  · intro x hx
    have hxL : x ∈ L.ker := by
      rcases hx with ⟨z, rfl⟩
      simp only [residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection]
      exact L.ker.starProjection_apply_mem _
    simpa only [residualMap, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr hxL] using hlower x (hker hxL)

/-- Cap the lower bound by K so the fraction is automatically in (0,1]. -/
def dictionaryCaptureFraction (c K : ℝ) : ℝ := (min c K / K) ^ 2

theorem dictionaryCaptureFraction_bounds {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    0 < dictionaryCaptureFraction c K ∧ dictionaryCaptureFraction c K ≤ 1 :=
  contraction_ratio_bounds (lt_min hc hK) hK (min_le_right c K)

/-- A fixed admissible frame on the initially unobserved space generates a
proved rate and operator-residual collapse for the actual greedy sequence. -/
theorem greedy_repair_from_dictionary_frame (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2) :
    (∀ n, residualTrace D (greedyNativeSequence D M s hs L₀ n) ≤
      (1 - dictionaryCaptureFraction c K / s.card) ^ n * residualTrace D L₀) ∧
    Tendsto (fun n => xi D (greedyNativeSequence D M s hs L₀ n)) atTop (𝓝 0) := by
  have hc' : 0 < min c K := lt_min hc hK
  have hlower' : ∀ x ∈ L₀.ker, (min c K) ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2 := by
    intro x hx
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc'.le (min_le_left c K) 2) (sq_nonneg _)).trans (hlower x hx)
  have hcover (n : ℕ) := dictionary_coverage_of_frame D
    (greedyNativeSequence D M s hs L₀ n) L₀ M s
    (greedy_sequence_kernel_le_start D M s hs L₀ n) hK hupper hlower'
  obtain ⟨hpos, hle⟩ := dictionaryCaptureFraction_bounds hc hK
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  exact ⟨greedy_sequence_bound D M s hs L₀ (hle.trans hcard) hcover,
    greedy_sequence_residual_tendsto_zero D M s hs L₀ hpos (hle.trans hcard) hcover⟩

omit [FiniteDimensional ℝ H] in
/-- Later native kernels are contained in earlier ones. -/
theorem greedy_sequence_kernel_antitone (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) :
    Antitone (fun n => (greedyNativeSequence D M s hs L₀ n).ker) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [greedyNativeSequence, greedyNativeStep, nativeExtension_kernel, ker_joint]
  exact inf_le_left

/-- Once a probe's kernel contains the native kernel, its capture score is zero. -/
theorem captureScore_eq_zero_of_kernel_le (D : E →L[ℝ] G) (L : E →L[ℝ] E)
    (N : E →L[ℝ] H) (hker : L.ker ≤ N.ker) : captureScore D L N = 0 := by
  have heq : (joint L N).ker = L.ker := by
    rw [ker_joint, inf_eq_left.mpr hker]
  rw [score_eq_loss, residualTrace, residualTrace, xi_eq_of_ker_eq D _ _ heq]
  exact sub_self _

/-- On the fixed finite response, zero residual trace is equivalent to zero Xi. -/
theorem residualTrace_eq_zero_iff (D : E →L[ℝ] G) (L : E →L[ℝ] E) :
    residualTrace D L = 0 ↔ xi D L = 0 := by
  constructor
  · intro htrace
    have hlim : Tendsto (fun _ : ℕ => xi D L) atTop (𝓝 0) :=
      finite_positive_trace_tendsto_zero _ (fun _ => xi_positive D L) (by
        change Tendsto (fun _ : ℕ => residualTrace D L) atTop (𝓝 0)
        simpa only [htrace] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · intro hxi
    simp [residualTrace, hxi]

omit [FiniteDimensional ℝ H] in
/-- Kernel nesting preserves an exactly zero target residual. -/
theorem greedy_sequence_zero_persists (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {n k : ℕ}
    (hn : xi D (greedyNativeSequence D M s hs L₀ n) = 0) (hnk : n ≤ k) :
    xi D (greedyNativeSequence D M s hs L₀ k) = 0 := by
  have hzero (L : E →L[ℝ] E) : xi D L = 0 ↔ L.ker ≤ D.ker :=
    (exact_adequacy D L).1.trans ((exact_adequacy D L).2.1.trans
      (exact_adequacy D L).2.2)
  exact (hzero _).mpr ((greedy_sequence_kernel_antitone D M s hs L₀ hnk).trans
    ((hzero _).mp hn))

/-- A nonzero residual forces strictly positive capture by the selected probe. -/
theorem greedy_dictionary_capture_pos (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2)
    (n : ℕ) (hn : xi D (greedyNativeSequence D M s hs L₀ n) ≠ 0) :
    0 < captureScore D (greedyNativeSequence D M s hs L₀ n)
      (M (greedyIndex D (greedyNativeSequence D M s hs L₀ n) M s hs)) := by
  have ht : 0 < residualTrace D (greedyNativeSequence D M s hs L₀ n) :=
    lt_of_le_of_ne (residualTrace_nonnegative _ _)
      (fun h => hn ((residualTrace_eq_zero_iff _ _).mp h.symm))
  have hcover := dictionary_coverage_of_frame D
    (greedyNativeSequence D M s hs L₀ n) L₀ M s
    (greedy_sequence_kernel_le_start D M s hs L₀ n) hK hupper hlower
  exact (mul_pos (div_pos (sq_pos_of_pos (div_pos hc hK))
    (Nat.cast_pos.mpr hs.card_pos)) ht).trans_le
    (greedy_capture D _ M s hs ((c / K) ^ 2) hcover)

/-- Every step with a nonzero residual selects an index different from all earlier choices.
This holds for the existing selector, with arbitrary ties. -/
theorem greedy_dictionary_index_ne_of_lt (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2)
    {j k : ℕ} (hjk : j < k) (hk : xi D (greedyNativeSequence D M s hs L₀ k) ≠ 0) :
    greedyIndex D (greedyNativeSequence D M s hs L₀ j) M s hs ≠
      greedyIndex D (greedyNativeSequence D M s hs L₀ k) M s hs := by
  intro heq
  have hker : (greedyNativeSequence D M s hs L₀ k).ker ≤
      (M (greedyIndex D (greedyNativeSequence D M s hs L₀ j) M s hs)).ker := by
    calc
      _ ≤ (greedyNativeSequence D M s hs L₀ (j + 1)).ker :=
        greedy_sequence_kernel_antitone D M s hs L₀ (Nat.succ_le_of_lt hjk)
      _ ≤ _ := by
        rw [greedyNativeSequence, greedyNativeStep, nativeExtension_kernel, ker_joint]
        exact inf_le_right
  have hscore := captureScore_eq_zero_of_kernel_le D _ _ hker
  rw [heq] at hscore
  have hpos := greedy_dictionary_capture_pos D M s hs L₀ hc hK hupper hlower k hk
  rw [hscore] at hpos
  exact lt_irrefl _ hpos

/-- The actual greedy repair terminates exactly within the dictionary cardinality,
and remains exact at every later stage. -/
theorem greedy_termination_from_dictionary_frame (D : E →L[ℝ] G)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty)
    (L₀ : E →L[ℝ] E) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2) :
    ∃ n ≤ s.card, xi D (greedyNativeSequence D M s hs L₀ n) = 0 ∧
      ∀ k, n ≤ k → xi D (greedyNativeSequence D M s hs L₀ k) = 0 := by
  classical
  suffices hex : ∃ n ≤ s.card, xi D (greedyNativeSequence D M s hs L₀ n) = 0 by
    obtain ⟨n, hn, hz⟩ := hex
    exact ⟨n, hn, hz, fun k hnk => greedy_sequence_zero_persists D M s hs L₀ hz hnk⟩
  by_contra hno
  have hne (k : ℕ) (hk : k ≤ s.card) :
      xi D (greedyNativeSequence D M s hs L₀ k) ≠ 0 := by
    intro hz
    exact hno ⟨k, hk, hz⟩
  let f : Fin (s.card + 1) → ↥s := fun k =>
    ⟨greedyIndex D (greedyNativeSequence D M s hs L₀ k) M s hs,
      (greedy_mem_max D _ M s hs).1⟩
  have hf : Function.Injective f := by
    intro j k heq
    have hval := congrArg Subtype.val heq
    change greedyIndex D (greedyNativeSequence D M s hs L₀ j) M s hs =
      greedyIndex D (greedyNativeSequence D M s hs L₀ k) M s hs at hval
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with hjk | hjk | hkj
    · exact False.elim ((greedy_dictionary_index_ne_of_lt D M s hs L₀ hc hK
        hupper hlower hjk (hne k (by omega))) hval)
    · exact hjk
    · exact False.elim ((greedy_dictionary_index_ne_of_lt D M s hs L₀ hc hK
        hupper hlower hkj (hne j (by omega))) hval.symm)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Every stage with a nonzero target residual strictly decreases the native kernel. -/
theorem greedy_dictionary_kernel_strict (D : E →L[ℝ] G) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (L₀ : E →L[ℝ] E) {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2)
    (n : ℕ) (hn : xi D (greedyNativeSequence D M s hs L₀ n) ≠ 0) :
    (greedyNativeSequence D M s hs L₀ (n + 1)).ker <
      (greedyNativeSequence D M s hs L₀ n).ker := by
  apply lt_of_le_of_ne (greedy_sequence_kernel_antitone D M s hs L₀ (Nat.le_succ n))
  intro heq
  have hxi := xi_eq_of_ker_eq D _ _ heq
  have hnative := nativeExtension_xi D (greedyNativeSequence D M s hs L₀ n)
    (M (greedyIndex D (greedyNativeSequence D M s hs L₀ n) M s hs))
  change xi D (greedyNativeSequence D M s hs L₀ (n + 1)) = _ at hnative
  have hscore := score_eq_loss D (greedyNativeSequence D M s hs L₀ n)
    (M (greedyIndex D (greedyNativeSequence D M s hs L₀ n) M s hs))
  simp only [residualTrace, ← hnative, hxi, sub_self] at hscore
  have hpos := greedy_dictionary_capture_pos D M s hs L₀ hc hK hupper hlower n hn
  rw [hscore] at hpos
  exact lt_irrefl _ hpos

/-- Exact greedy termination also occurs within the dimension of the initial kernel. -/
theorem greedy_termination_from_dictionary_frame_finrank (D : E →L[ℝ] G)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty)
    (L₀ : E →L[ℝ] E) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2) :
    ∃ n ≤ Module.finrank ℝ L₀.ker,
      xi D (greedyNativeSequence D M s hs L₀ n) = 0 ∧
      ∀ k, n ≤ k → xi D (greedyNativeSequence D M s hs L₀ k) = 0 := by
  suffices hex : ∃ n ≤ Module.finrank ℝ L₀.ker,
      xi D (greedyNativeSequence D M s hs L₀ n) = 0 by
    obtain ⟨n, hn, hz⟩ := hex
    exact ⟨n, hn, hz, fun k hnk => greedy_sequence_zero_persists D M s hs L₀ hz hnk⟩
  by_contra hno
  have hne (k : ℕ) (hk : k ≤ Module.finrank ℝ L₀.ker) :
      xi D (greedyNativeSequence D M s hs L₀ k) ≠ 0 := by
    intro hz
    exact hno ⟨k, hk, hz⟩
  have hdim (n : ℕ) : n ≤ Module.finrank ℝ L₀.ker + 1 →
      Module.finrank ℝ (greedyNativeSequence D M s hs L₀ n).ker + n ≤
        Module.finrank ℝ L₀.ker := by
    induction n with
    | zero => intro _; simp [greedyNativeSequence]
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hdrop := Submodule.finrank_lt_finrank_of_lt
        (greedy_dictionary_kernel_strict D M s hs L₀ hc hK hupper hlower n (hne n (by omega)))
      omega
  have := hdim (Module.finrank ℝ L₀.ker + 1) le_rfl
  omega

/-- A single exact termination stage satisfies both the dictionary and kernel-dimension bounds. -/
theorem greedy_termination_from_dictionary_frame_min (D : E →L[ℝ] G)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (hs : s.Nonempty)
    (L₀ : E →L[ℝ] E) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hupper : ∀ i ∈ s, ‖M i‖ ≤ K)
    (hlower : ∀ x ∈ L₀.ker, c ^ 2 * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖M i x‖ ^ 2) :
    ∃ n ≤ min s.card (Module.finrank ℝ L₀.ker),
      xi D (greedyNativeSequence D M s hs L₀ n) = 0 ∧
      ∀ k, n ≤ k → xi D (greedyNativeSequence D M s hs L₀ k) = 0 := by
  obtain ⟨j, hj, hzj, hpj⟩ :=
    greedy_termination_from_dictionary_frame D M s hs L₀ hc hK hupper hlower
  obtain ⟨k, hk, hzk, hpk⟩ :=
    greedy_termination_from_dictionary_frame_finrank D M s hs L₀ hc hK hupper hlower
  rcases le_total j k with hjk | hkj
  · exact ⟨j, le_min hj (hjk.trans hk), hzj, hpj⟩
  · exact ⟨k, le_min (hkj.trans hj) hk, hzk, hpk⟩

end SixBirdsNeedles.MainCore
