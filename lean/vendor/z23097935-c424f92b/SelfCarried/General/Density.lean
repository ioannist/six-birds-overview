import SelfCarried.General.C2Adapter
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Under empty supply, every full lifetime window of a continuously
present target capability contains a firing that produces it. -/
theorem Run.safe_window_has_output {O : Operational C R} {B T : Finset C}
    (ρ : Run O B (Contract.empty O)) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t))
    (c : C) (hc : c ∈ T) (u : Nat) (hu : t₀ ≤ u) :
    ∃ j r, u ≤ j ∧ j < u + O.lifetime c ∧
      r ∈ ρ.fires j ∧ O.rules.output r = c := by
  have hp : c ∈ O.present (ρ.states (u + O.lifetime c)) :=
    hsafe _ (by omega) hc
  obtain ⟨j, hju, hjt, hren⟩ := ρ.recent_explanation u
    (u + O.lifetime c) c (by omega) hp
  rcases Finset.mem_union.mp hren with hf | he
  · obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hf
    exact ⟨j, r, hju, hjt, hr, ho⟩
  · simpa [Contract.empty] using he

/-- Domain of disjoint full-lifetime windows in a finite horizon. -/
abbrev DensityDomain (O : Operational C R) (T : Finset C) (N : Nat) :=
  Σ c : {c : C // c ∈ T}, Fin (N / O.lifetime c.val)

/-- Every firing occurrence in the horizon, counted with its rule label. -/
abbrev DensityEvents {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (t₀ N : Nat) :=
  Σ j : Fin N, {r : R // r ∈ ρ.fires (t₀ + j.val)}

/-- A chosen firing in the full lifetime window indexed by `p`. -/
noncomputable def Run.windowWitness {O : Operational C R} {B T : Finset C}
    (ρ : Run O B (Contract.empty O)) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t))
    (N : Nat) (p : DensityDomain O T N) :
    {jr : Nat × R //
      t₀ + p.2.val * O.lifetime p.1.val ≤ jr.1 ∧
      jr.1 < t₀ + (p.2.val + 1) * O.lifetime p.1.val ∧
      jr.2 ∈ ρ.fires jr.1 ∧ O.rules.output jr.2 = p.1.val} := by
  classical
  let c := p.1.val
  let i := p.2.val
  have hex : ∃ jr : Nat × R,
      t₀ + p.2.val * O.lifetime p.1.val ≤ jr.1 ∧
      jr.1 < t₀ + (p.2.val + 1) * O.lifetime p.1.val ∧
      jr.2 ∈ ρ.fires jr.1 ∧ O.rules.output jr.2 = p.1.val := by
    obtain ⟨j, r, hlo, hhi, hr, hout⟩ :=
      ρ.safe_window_has_output t₀ hsafe c p.1.property
        (t₀ + i * O.lifetime c) (by omega)
    exact ⟨(j,r), hlo, by nlinarith, hr, hout⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- D1-T4.3: a schedule that keeps `T` present maps all disjoint
full-lifetime windows injectively into firing occurrences. -/
noncomputable def Run.densityInjection {O : Operational C R} {B T : Finset C}
    (ρ : Run O B (Contract.empty O)) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t))
    (N : Nat) : DensityDomain O T N → DensityEvents ρ t₀ N := by
  classical
  intro p
  let c := p.1.val
  let i := p.2.val
  let w := ρ.windowWitness t₀ hsafe N p
  have hlow := w.property.1
  have hupp := w.property.2.1
  have hr := w.property.2.2.1
  have hibound : (i+1) * O.lifetime c ≤ N := by
    have hi : i+1 ≤ N / O.lifetime c := by
      simpa [i, c] using (Nat.succ_le_iff.mpr p.2.isLt)
    have hmul := Nat.mul_le_mul_right (O.lifetime c) hi
    have hdiv := Nat.div_mul_le_self N (O.lifetime c)
    nlinarith
  have hdelta : w.val.1 - t₀ < N := by
    have htot : w.val.1 < t₀ + N :=
      lt_of_lt_of_le hupp (Nat.add_le_add_left hibound t₀)
    omega
  refine ⟨⟨w.val.1-t₀, hdelta⟩, ⟨w.val.2, ?_⟩⟩
  have hjeq : t₀ + (w.val.1-t₀) = w.val.1 := by omega
  simpa only [hjeq] using hr

/-- The window-to-firing map is injective because different capabilities
need different output rules and windows for one capability do not overlap. -/
theorem Run.densityInjection_injective {O : Operational C R} {B T : Finset C}
    (ρ : Run O B (Contract.empty O)) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t))
    (N : Nat) : Function.Injective (ρ.densityInjection t₀ hsafe N) := by
  classical
  intro a b hab
  rcases a with ⟨ca, ia⟩
  rcases b with ⟨cb, ib⟩
  let wa := ρ.windowWitness t₀ hsafe N ⟨ca, ia⟩
  let wb := ρ.windowWitness t₀ hsafe N ⟨cb, ib⟩
  -- The selected firing label determines the capability.
  have hrEq : (ρ.densityInjection t₀ hsafe N ⟨ca, ia⟩).2.val =
      (ρ.densityInjection t₀ hsafe N ⟨cb, ib⟩).2.val :=
    congrArg (fun z : DensityEvents ρ t₀ N => z.2.val) hab
  have hjEq : (ρ.densityInjection t₀ hsafe N ⟨ca, ia⟩).1.val =
      (ρ.densityInjection t₀ hsafe N ⟨cb, ib⟩).1.val :=
    congrArg (fun z : DensityEvents ρ t₀ N => z.1.val) hab
  change wa.val.2 = wb.val.2 at hrEq
  change wa.val.1 - t₀ = wb.val.1 - t₀ at hjEq
  have hwa := wa.property
  have hwb := wb.property
  have hj : wa.val.1 = wb.val.1 := by omega
  have hc : ca.val = cb.val := by
    calc
      ca.val = O.rules.output wa.val.2 := hwa.2.2.2.symm
      _ = O.rules.output wb.val.2 := by rw [hrEq]
      _ = cb.val := hwb.2.2.2
  have hca : ca = cb := Subtype.ext hc
  subst cb
  have hi : ia.val = ib.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := Nat.mul_le_mul_right (O.lifetime ca.val)
        (show ia.val+1 ≤ ib.val by omega)
      nlinarith [hwa.2.1, hwb.1]
    · have hmul := Nat.mul_le_mul_right (O.lifetime ca.val)
        (show ib.val+1 ≤ ia.val by omega)
      nlinarith [hwb.2.1, hwa.1]
  have hieq : ia = ib := Fin.ext hi
  subst ib
  rfl

/-- D1-T4.3: the full-window count is bounded by finite firing capacity.
This is stronger than the catalog's count with a `-|T|` slack term. -/
theorem Operational.density_window_bound (O : Operational C R)
    (B T : Finset C) (k : Nat) (hcap : O.capacity = some k)
    (hcarry : O.SelfCarried B T) (N : Nat) :
    (∑ c ∈ T, N / O.lifetime c) ≤ k * N := by
  classical
  obtain ⟨ρ, t₀, hsafe⟩ := hcarry
  let D := DensityDomain O T N
  let E := DensityEvents ρ t₀ N
  have hinj : Fintype.card D ≤ Fintype.card E :=
    Fintype.card_le_of_injective (ρ.densityInjection t₀ hsafe N)
      (ρ.densityInjection_injective t₀ hsafe N)
  have hD : Fintype.card D = ∑ c ∈ T, N / O.lifetime c := by
    simp only [D, DensityDomain, Fintype.card_sigma, Fintype.card_fin]
    exact (Finset.sum_subtype T (by intro x; rfl)
      (fun c => N / O.lifetime c)).symm
  have hE : Fintype.card E = ∑ j ∈ Finset.range N, (ρ.fires (t₀+j)).card := by
    simp only [E, DensityEvents, Fintype.card_sigma, Fintype.card_subtype]
    simpa using Fin.sum_univ_eq_sum_range
      (fun j => (ρ.fires (t₀+j)).card) N
  have hcap_each : ∀ j ∈ Finset.range N, (ρ.fires (t₀+j)).card ≤ k := by
    intro j _
    exact (ρ.admissible (t₀+j)).2 k hcap
  have hsum := Finset.sum_le_sum hcap_each
  rw [hD, hE] at hinj
  calc
    _ ≤ ∑ j ∈ Finset.range N, (ρ.fires (t₀+j)).card := hinj
    _ ≤ ∑ _j ∈ Finset.range N, k := hsum
    _ = k * N := by simp [mul_comm]

/-- D1-T4.3: the catalog's stated finite-window inequality follows
from the stronger disjoint-window count. -/
theorem Operational.density_catalog_bound (O : Operational C R)
    (B T : Finset C) (k : Nat) (hcap : O.capacity = some k)
    (hcarry : O.SelfCarried B T) (N : Nat) :
    (∑ c ∈ T, N / O.lifetime c) - T.card ≤ k * N :=
  (Nat.sub_le _ _).trans (O.density_window_bound B T k hcap hcarry N)

/-- A natural quotient is within one of its rational quotient. -/
private theorem rational_le_nat_div_add_one (N L : Nat) (hL : 0 < L) :
    (N : ℚ) / (L : ℚ) ≤ ((N / L : Nat) : ℚ) + 1 := by
  have hpos : (0 : ℚ) < L := by exact_mod_cast hL
  have hmod : ((N % L : Nat) : ℚ) < L := by
    exact_mod_cast Nat.mod_lt N hL
  have hdecomp : (N : ℚ) = (L : ℚ) * ((N / L : Nat) : ℚ) + (N % L : Nat) := by
    exact_mod_cast (Nat.div_add_mod N L).symm
  apply (div_le_iff₀ hpos).2
  nlinarith

/-- D1-T4.3, rational density necessity. The catalog's finite-window bound
has one cardinality slack, while the floor approximation contributes another;
both vanish in the Archimedean limit. -/
theorem Operational.density_necessity (O : Operational C R)
    (B T : Finset C) (k : Nat) (hcap : O.capacity = some k)
    (hcarry : O.SelfCarried B T) :
    (∑ c ∈ T, (1 : ℚ) / O.lifetime c) ≤ k := by
  classical
  let s : ℚ := ∑ c ∈ T, (1 : ℚ) / O.lifetime c
  by_contra hle
  have hd : (0 : ℚ) < s - k := sub_pos.mpr (lt_of_not_ge hle)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (T.card : ℚ)) / (s - k))
  have hNpos : 0 < N := by
    have : (0 : ℚ) ≤ (2 * (T.card : ℚ)) / (s - k) :=
      div_nonneg (by positivity) (le_of_lt hd)
    exact_mod_cast (lt_of_le_of_lt this hN)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hfloor : (∑ c ∈ T, N / O.lifetime c) ≤ k * N + T.card := by
    have h := O.density_catalog_bound B T k hcap hcarry N
    omega
  have hfloorq : ((∑ c ∈ T, N / O.lifetime c : Nat) : ℚ) ≤
      (k : ℚ) * N + T.card := by exact_mod_cast hfloor
  have hsum : (N : ℚ) * s ≤
      ((∑ c ∈ T, N / O.lifetime c : Nat) : ℚ) + T.card := by
    have hterm : ∀ c ∈ T, (N : ℚ) / O.lifetime c ≤
        ((N / O.lifetime c : Nat) : ℚ) + 1 := by
      intro c _
      exact rational_le_nat_div_add_one N (O.lifetime c) (O.lifetime_pos c)
    have h : (∑ c ∈ T, (N : ℚ) / O.lifetime c) ≤
        Finset.sum T (fun c => ((N / O.lifetime c : Nat) : ℚ) + 1) :=
      Finset.sum_le_sum hterm
    have hcast : Finset.sum T (fun c => ((N / O.lifetime c : Nat) : ℚ) + 1) =
        ((∑ c ∈ T, N / O.lifetime c : Nat) : ℚ) + T.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, Nat.cast_sum, Nat.cast_one]
    have hmul : (∑ c ∈ T, (N : ℚ) / O.lifetime c) = (N : ℚ) * s := by
      simp only [s, Finset.mul_sum]
      congr 1
      ext c
      ring
    rw [hcast, hmul] at h
    exact h
  have hlim : (N : ℚ) * (s - k) ≤ 2 * T.card := by nlinarith
  have hlarge : 2 * (T.card : ℚ) < (N : ℚ) * (s - k) := by
    have := (div_lt_iff₀ hd).mp hN
    nlinarith
  exact (not_lt_of_ge hlim) hlarge

end SelfCarried
