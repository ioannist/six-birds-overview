import AccessRank.Core
import Mathlib.Tactic

namespace AccessRank.General

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The admitted span at a generation stage. -/
def generationSpan (G : ProbeGeneration V) (k : ℕ) :
    Submodule ℚ (Module.Dual ℚ V) :=
  Submodule.span ℚ (G.family k : Set (Module.Dual ℚ V))

/-- T5.1: adding probes cannot shrink their span. -/
theorem generationSpan_mono (G : ProbeGeneration V) (k : ℕ) :
    generationSpan G k ≤ generationSpan G (k + 1) := by
  apply Submodule.span_mono
  exact G.monotone k

/-- The number of strict span increases before stage `N`. -/
noncomputable def strictIncreaseCount (G : ProbeGeneration V) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun k =>
    generationSpan G k < generationSpan G (k + 1))).card

theorem strictIncreaseCount_succ_of_lt (G : ProbeGeneration V) (N : ℕ)
    (h : generationSpan G N < generationSpan G (N + 1)) :
    strictIncreaseCount G (N + 1) = strictIncreaseCount G N + 1 := by
  classical
  unfold strictIncreaseCount
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h]
  exact Finset.card_insert_of_notMem (by simp)

theorem strictIncreaseCount_succ_of_not_lt (G : ProbeGeneration V) (N : ℕ)
    (h : ¬ generationSpan G N < generationSpan G (N + 1)) :
    strictIncreaseCount G (N + 1) = strictIncreaseCount G N := by
  classical
  unfold strictIncreaseCount
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

/-- T5.1: a monotone probe chain has at most the initial dimension gap's
worth of strict rank increases, in every finite prefix. -/
theorem strict_increases_bound [FiniteDimensional ℚ V]
    (G : ProbeGeneration V) (N : ℕ) :
    strictIncreaseCount G N ≤
      Module.finrank ℚ V - Module.finrank ℚ (generationSpan G 0) := by
  classical
  have hstage : ∀ j : ℕ,
      strictIncreaseCount G j + Module.finrank ℚ (generationSpan G 0) ≤
        Module.finrank ℚ (generationSpan G j) := by
    intro j
    induction j with
    | zero => simp [strictIncreaseCount]
    | succ j ih =>
      have hle := generationSpan_mono G j
      by_cases hstrict : generationSpan G j < generationSpan G (j + 1)
      · have hd := Submodule.finrank_lt_finrank_of_lt hstrict
        rw [strictIncreaseCount_succ_of_lt G j hstrict]
        omega
      · have hd := Submodule.finrank_mono hle
        rw [strictIncreaseCount_succ_of_not_lt G j hstrict]
        omega
  have htop : Module.finrank ℚ (generationSpan G N) ≤ Module.finrank ℚ V := by
    exact (Submodule.finrank_le (generationSpan G N)).trans_eq
      (Subspace.dual_finrank_eq (K := ℚ) (V := V))
  have hzero : Module.finrank ℚ (generationSpan G 0) ≤ Module.finrank ℚ V := by
    exact (Submodule.finrank_le (generationSpan G 0)).trans_eq
      (Subspace.dual_finrank_eq (K := ℚ) (V := V))
  have := hstage N
  omega

/-- T5.1: an arbitrary monotone finite-dimensional probe chain eventually
stabilizes, although an early plateau alone need not be final. -/
theorem generation_eventually_constant [FiniteDimensional ℚ V]
    (G : ProbeGeneration V) :
    ∃ k : ℕ, ∀ j ≥ k,
      generationSpan G j = generationSpan G k := by
  classical
  let S := generationSpan G
  let d := Module.finrank ℚ V
  let ranks : Finset ℕ := (Finset.range (d + 1)).filter
    (fun r => ∃ k : ℕ, Module.finrank ℚ (S k) = r)
  have hbound (k : ℕ) : Module.finrank ℚ (S k) ≤ d := by
    exact (Submodule.finrank_le (S k)).trans_eq
      (Subspace.dual_finrank_eq (K := ℚ) (V := V))
  have hrank_mem (k : ℕ) : Module.finrank ℚ (S k) ∈ ranks := by
    simp only [ranks, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hbound k; omega, k, rfl⟩
  have hnonempty : ranks.Nonempty := ⟨_, hrank_mem 0⟩
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (Finset.max'_mem ranks hnonempty)).2
  refine ⟨k, ?_⟩
  intro j hkj
  have hle : S k ≤ S j := monotone_nat_of_le_succ (generationSpan_mono G) hkj
  have hdim : Module.finrank ℚ (S k) = Module.finrank ℚ (S j) := by
    have hmax := Finset.le_max' ranks _ (hrank_mem j)
    have hmin := Submodule.finrank_mono hle
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- T5.2: one fixed span operator makes a plateau permanent. -/
theorem span_determined_plateau_final (R : SpanDeterminedRule V)
    (k : ℕ) (hplateau : generationSpan R.generation (k + 1) =
      generationSpan R.generation k) :
    ∀ j ≥ k, generationSpan R.generation j =
      generationSpan R.generation k := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.add_succ]
    have heq := R.evolves (k + d)
    change generationSpan R.generation (k + d + 1) =
      R.step (generationSpan R.generation (k + d)) at heq
    rw [heq, ih (by omega)]
    have hbase := R.evolves k
    change generationSpan R.generation (k + 1) =
      R.step (generationSpan R.generation k) at hbase
    rw [← hbase, hplateau]

/-- T5.2: a finite-dimensional span-determined chain reaches its first
plateau no later than the available dimension gap. -/
theorem span_determined_plateau_exists [FiniteDimensional ℚ V]
    (R : SpanDeterminedRule V) :
    ∃ k ≤ Module.finrank ℚ V -
        Module.finrank ℚ (generationSpan R.generation 0),
      generationSpan R.generation (k + 1) =
        generationSpan R.generation k := by
  classical
  let S := generationSpan R.generation
  let d := Module.finrank ℚ V - Module.finrank ℚ (S 0)
  by_contra h
  push_neg at h
  have hstrict (k : ℕ) (hk : k ≤ d) : S k < S (k + 1) := by
    exact lt_of_le_of_ne (generationSpan_mono R.generation k) (h k hk).symm
  have hrank : ∀ j : ℕ, j ≤ d + 1 →
      Module.finrank ℚ (S 0) + j ≤ Module.finrank ℚ (S j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := by omega
      have hd := Submodule.finrank_lt_finrank_of_lt (hstrict j hj')
      have hi := ih (by omega)
      omega
  have htop : Module.finrank ℚ (S (d + 1)) ≤ Module.finrank ℚ V := by
    exact (Submodule.finrank_le (S (d + 1))).trans_eq
      (Subspace.dual_finrank_eq (K := ℚ) (V := V))
  have hzero : Module.finrank ℚ (S 0) ≤ Module.finrank ℚ V := by
    exact (Submodule.finrank_le (S 0)).trans_eq
      (Subspace.dual_finrank_eq (K := ℚ) (V := V))
  have hlast := hrank (d + 1) (by omega)
  dsimp [d] at *
  omega

/-- The fixed subspace update induced by a finite family of state
endomorphisms. -/
def krylovSpanStep (operators : Finset (V →ₗ[ℚ] V))
    (S : Submodule ℚ (Module.Dual ℚ V)) :
    Submodule ℚ (Module.Dual ℚ V) :=
  S ⊔ ⨆ A ∈ operators, S.map A.dualMap

/-- T5.3: the span of the next Krylov family depends only on the current
span, not on the particular finite list of generating probes. -/
theorem krylov_span_evolves
    [DecidableEq (Module.Dual ℚ V)] [DecidableEq (V →ₗ[ℚ] V)]
    (K : KrylovRule V) (k : ℕ) :
    generationSpan K.generation (k + 1) =
      krylovSpanStep K.operators (generationSpan K.generation k) := by
  classical
  let F := K.generation.family k
  have hb : ((F.biUnion (fun ℓ => K.operators.image (fun A => ℓ.comp A)) :
      Finset (Module.Dual ℚ V)) : Set (Module.Dual ℚ V)) =
      ⋃ A ∈ K.operators, A.dualMap '' (F : Set (Module.Dual ℚ V)) := by
    ext f
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨ℓ, hℓ, A, hA, rfl⟩
      exact ⟨A, hA, ℓ, hℓ, rfl⟩
    · rintro ⟨A, hA, ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, A, hA, rfl⟩
  change Submodule.span ℚ (K.generation.family (k + 1) :
    Set (Module.Dual ℚ V)) = _
  rw [K.evolves k, Finset.coe_union, Submodule.span_union, hb]
  simp only [Submodule.span_iUnion]
  simp_rw [← Submodule.map_span]
  rfl

/-- T5.3: every D2-D9 Krylov rule supplies a span-determined rule. -/
def KrylovRule.toSpanDeterminedRule
    [DecidableEq (Module.Dual ℚ V)] [DecidableEq (V →ₗ[ℚ] V)]
    (K : KrylovRule V) : SpanDeterminedRule V where
  generation := K.generation
  step := krylovSpanStep K.operators
  evolves := krylov_span_evolves K

end AccessRank.General
