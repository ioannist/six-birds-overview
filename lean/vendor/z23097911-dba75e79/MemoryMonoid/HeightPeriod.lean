import MemoryMonoid.FunctionalGraph
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Lean.Elab.Tactic.Omega

universe u

namespace MemoryMonoid

/-- The stabilized image at a specified height. -/
abbrev StableImage
    {α : Type u}
    (L : Transformation α)
    (height : Nat) :=
  {x : α // ImageAt L height x}

/-- The action induced by `L` on one of its reached images. -/
def stableImageAction
    {α : Type u}
    (L : Transformation α)
    (height : Nat) :
    Transformation (StableImage L height) :=
  fun x =>
    ⟨L x.1, by
      rcases x.2 with ⟨y, hy⟩
      refine ⟨L y, ?_⟩
      rw [Transformation.iterate_apply_comm, hy]⟩

/-- Iteration of the reached-image action agrees pointwise with iteration of
the original transformation. -/
theorem stableImageAction_iterate_val
    {α : Type u}
    (L : Transformation α)
    (height n : Nat)
    (x : StableImage L height) :
    (Transformation.iterate (stableImageAction L height) n x).1 =
      Transformation.iterate L n x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [Transformation.iterate_succ_apply]
      exact ih (stableImageAction L height x)

/-- At an image plateau the reached-image action is onto. -/
theorem stableImageAction_surjective
    {α : Type u}
    (L : Transformation α)
    (height : Nat)
    (hStable : ImageStableAt L height) :
    Function.Surjective (stableImageAction L height) := by
  intro x
  have hx : ImageAt L (height + 1) x.1 := (hStable x.1).1 x.2
  rcases hx with ⟨y, hy⟩
  let preimage : StableImage L height :=
    ⟨Transformation.iterate L height y, ⟨y, rfl⟩⟩
  refine ⟨preimage, Subtype.ext ?_⟩
  change L (Transformation.iterate L height y) = x.1
  rw [← Transformation.iterate_apply_comm L height y]
  exact hy

/-- The reached-image action at a plateau, regarded as a permutation. -/
noncomputable def stableImagePermutation
    {α : Type u}
    [Finite α]
    (L : Transformation α)
    (height : Nat)
    (hStable : ImageStableAt L height) :
    Equiv.Perm (StableImage L height) := by
  classical
  exact Equiv.ofBijective (stableImageAction L height)
    ⟨Finite.injective_iff_surjective.mpr
        (stableImageAction_surjective L height hStable),
      stableImageAction_surjective L height hStable⟩

/-- Powers of the plateau permutation agree with the project iteration
convention. -/
theorem stableImagePermutation_pow_val
    {α : Type u}
    [Finite α]
    (L : Transformation α)
    (height : Nat)
    (hStable : ImageStableAt L height)
    (n : Nat)
    (x : StableImage L height) :
    (((stableImagePermutation L height hStable) ^ n) x).1 =
      Transformation.iterate L n x.1 := by
  classical
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ]
      change
        (((stableImagePermutation L height hStable) ^ n)
          (stableImagePermutation L height hStable x)).1 = _
      rw [ih]
      rfl

/-- Equality of two powers forces an image plateau at the earlier exponent. -/
theorem imageStableAt_of_recursAt
    {α : Type u}
    {L : Transformation α}
    {height period : Nat}
    (hPeriod : 0 < period)
    (hRecurs : RecursAt L height period) :
    ImageStableAt L height := by
  intro x
  constructor
  · intro hx
    have hxLater : ImageAt L (height + period) x := by
      rcases hx with ⟨y, hy⟩
      exact ⟨y, by rw [hRecurs, hy]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hPeriod
    subst period
    apply imageAt_add_subset L (height + 1) k
    have hIndex : height + (0 + k + 1) = height + 1 + k := by omega
    rw [← hIndex]
    exact hxLater
  · exact imageAt_succ_subset L height

/-- Finiteness of the transformation space forces some positive recurrence. -/
theorem exists_positive_recurrence
    {α : Type u}
    [Finite α]
    (L : Transformation α) :
    ∃ height period, 0 < period ∧ RecursAt L height period := by
  classical
  obtain ⟨m, n, hmn, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun k : Nat => Transformation.iterate L k)
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · refine ⟨m, n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    unfold RecursAt
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    exact hEq.symm
  · refine ⟨n, m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    unfold RecursAt
    rw [Nat.add_sub_of_le (Nat.le_of_lt hgt)]
    exact hEq

/-- Every finite transformation has an image-stabilization stage. -/
theorem exists_imageStableAt
    {α : Type u}
    [Finite α]
    (L : Transformation α) :
    ∃ height, ImageStableAt L height := by
  rcases exists_positive_recurrence L with
    ⟨height, period, hPeriod, hRecurs⟩
  exact ⟨height, imageStableAt_of_recursAt hPeriod hRecurs⟩

/-- A recurrence at a plateau is equivalent to the corresponding permutation
power being the identity. -/
theorem recursAt_iff_stableImagePermutation_pow_eq_one
    {α : Type u}
    [Finite α]
    (L : Transformation α)
    (height period : Nat)
    (hStable : ImageStableAt L height) :
    RecursAt L height period ↔
      (stableImagePermutation L height hStable) ^ period = 1 := by
  classical
  constructor
  · intro hRecurs
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rcases x.2 with ⟨y, hy⟩
    rw [stableImagePermutation_pow_val]
    change Transformation.iterate L period x.1 = x.1
    rw [← hy]
    rw [← Transformation.iterate_add_apply]
    exact congrFun hRecurs y
  · intro hPower
    unfold RecursAt
    funext y
    have hx : ImageAt L height (Transformation.iterate L height y) :=
      ⟨y, rfl⟩
    let x : StableImage L height :=
      ⟨Transformation.iterate L height y, hx⟩
    have hAt := congrArg (fun e : Equiv.Perm (StableImage L height) => e x) hPower
    have hVal := congrArg Subtype.val hAt
    rw [stableImagePermutation_pow_val] at hVal
    change Transformation.iterate L period
      (Transformation.iterate L height y) = _ at hVal
    rw [← Transformation.iterate_add_apply] at hVal
    exact hVal

/-- Construct the canonical least height and least positive period of a finite
transformation.  Both minima are obtained from proved nonempty predicates. -/
noncomputable def finiteHeightPeriodCertificate
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) :
    HeightPeriodCertificate L := by
  classical
  let heightExistence : ∃ height, ImageStableAt L height :=
    exists_imageStableAt L
  let height := Nat.find heightExistence
  have hStable : ImageStableAt L height := Nat.find_spec heightExistence
  let permutation := stableImagePermutation L height hStable
  let period := orderOf permutation
  have hPeriod : 0 < period := orderOf_pos permutation
  have hRecurs : RecursAt L height period :=
    (recursAt_iff_stableImagePermutation_pow_eq_one
      L height period hStable).2 (pow_orderOf_eq_one permutation)
  exact {
    height := height
    period := period
    period_pos := hPeriod
    image_stable := hStable
    recurrence := hRecurs
    height_minimal := by
      intro k hk hAt
      exact (Nat.not_lt_of_ge (Nat.find_min' heightExistence hAt)) hk
    period_minimal := by
      intro p hp hlt hAt
      have hPower :=
        (recursAt_iff_stableImagePermutation_pow_eq_one
          L height p hStable).1 hAt
      exact (Nat.not_lt_of_ge (orderOf_le_of_pow_eq_one hp hPower)) hlt
  }

/-- The permutation carried by a canonical height-period certificate. -/
noncomputable def eventualPermutation
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    Equiv.Perm (EventualImage C) :=
  stableImagePermutation L C.height C.image_stable

/-- The order of the eventual permutation is exactly the certified period. -/
theorem eventualPermutation_orderOf
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    orderOf (eventualPermutation C) = C.period := by
  classical
  apply Nat.le_antisymm
  · apply orderOf_le_of_pow_eq_one C.period_pos
    exact
      (recursAt_iff_stableImagePermutation_pow_eq_one
        L C.height C.period C.image_stable).1 C.recurrence
  · apply Nat.le_of_not_gt
    intro hlt
    have hPositive : 0 < orderOf (eventualPermutation C) :=
      orderOf_pos (eventualPermutation C)
    have hRecurs :=
      (recursAt_iff_stableImagePermutation_pow_eq_one
        L C.height (orderOf (eventualPermutation C)) C.image_stable).2
          (pow_orderOf_eq_one (eventualPermutation C))
    exact C.period_minimal _ hPositive hlt hRecurs

/-- Equality of ambient powers implies equality of the corresponding powers
of the eventual-image permutation. -/
theorem eventualPermutation_pow_eq_of_iterate_eq
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    {m n : Nat}
    (hEq : Transformation.iterate L m = Transformation.iterate L n) :
    (eventualPermutation C) ^ m = (eventualPermutation C) ^ n := by
  classical
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change
    (((stableImagePermutation L C.height C.image_stable) ^ m) x).1 =
      (((stableImagePermutation L C.height C.image_stable) ^ n) x).1
  rw [stableImagePermutation_pow_val, stableImagePermutation_pow_val]
  exact congrFun hEq x.1

/-- The certified period divides every recurrence period, including a
recurrence first observed after a different transient height. -/
theorem certificate_period_dvd_of_recursAt
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    {height period : Nat}
    (hRecurs : RecursAt L height period) :
    C.period ∣ period := by
  classical
  have hPower := eventualPermutation_pow_eq_of_iterate_eq C hRecurs
  have hPeriodPower : (eventualPermutation C) ^ period = 1 := by
    apply mul_left_cancel (a := (eventualPermutation C) ^ height)
    calc
      (eventualPermutation C) ^ height *
          (eventualPermutation C) ^ period =
        (eventualPermutation C) ^ (height + period) :=
          (pow_add _ _ _).symm
      _ = (eventualPermutation C) ^ height := hPower
      _ = (eventualPermutation C) ^ height * 1 := (mul_one _).symm
  rw [← eventualPermutation_orderOf C]
  exact orderOf_dvd_of_pow_eq_one hPeriodPower

/-- The canonical cyclic local group acting on the eventual image. -/
noncomputable abbrev CanonicalCyclicLocalGroup
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :=
  Subgroup.zpowers (eventualPermutation C)

/-- The canonical local group is cyclic by construction. -/
theorem canonicalCyclicLocalGroup_isCyclic
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    IsCyclic (CanonicalCyclicLocalGroup C) :=
  Subgroup.isCyclic_zpowers (eventualPermutation C)

/-- The canonical local group has exactly `period` elements. -/
theorem canonicalCyclicLocalGroup_card
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    Nat.card (CanonicalCyclicLocalGroup C) = C.period := by
  rw [Nat.card_zpowers, eventualPermutation_orderOf]

/-- Period above one is exactly nontriviality of the canonical cyclic local
group on the eventual image. -/
theorem period_gt_one_iff_canonicalCyclicLocalGroup_nontrivial
    {α : Type u}
    [Finite α]
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    1 < C.period ↔ Nontrivial (CanonicalCyclicLocalGroup C) := by
  rw [← canonicalCyclicLocalGroup_card C,
    Finite.one_lt_card_iff_nontrivial]

/-- Full proof-bearing conclusion of MM-T3. -/
structure HeightPeriodNormalFormConclusion
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) where
  certificate : HeightPeriodCertificate L
  recurrence : RecursAt L certificate.height certificate.period
  image_stable : ImageStableAt L certificate.height
  height_minimal :
    ∀ k, k < certificate.height → ¬ ImageStableAt L k
  period_minimal :
    ∀ p, 0 < p → p < certificate.period →
      Transformation.iterate L (certificate.height + p) ≠
        Transformation.iterate L certificate.height
  period_on_eventual_image :
    ∀ x : EventualImage certificate,
      Transformation.iterate L certificate.period x.1 = x.1
  cyclic : IsCyclic (CanonicalCyclicLocalGroup certificate)
  cyclic_card :
    Nat.card (CanonicalCyclicLocalGroup certificate) = certificate.period
  nontrivial_cyclic_iff :
    Nontrivial (CanonicalCyclicLocalGroup certificate) ↔
      1 < certificate.period

/-- MM-T3 constructs, for every finite carrier, the canonical least image
height and least positive recurrence.  Its eventual-image permutation
generates a cyclic local group whose cardinality is the period, so nontrivial
cyclic behavior is equivalent to period above one. -/
noncomputable def MM_T3_height_period_normal_form
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) :
    HeightPeriodNormalFormConclusion L := by
  let C := finiteHeightPeriodCertificate L
  exact {
    certificate := C
    recurrence := C.recurrence
    image_stable := C.image_stable
    height_minimal := C.height_minimal
    period_minimal := C.period_minimal
    period_on_eventual_image := iterate_period_on_eventualImage C
    cyclic := canonicalCyclicLocalGroup_isCyclic C
    cyclic_card := canonicalCyclicLocalGroup_card C
    nontrivial_cyclic_iff :=
      (period_gt_one_iff_canonicalCyclicLocalGroup_nontrivial C).symm
  }

/-- Any two proof-carrying normal forms for one transformation have the same
height and period. -/
theorem heightPeriodCertificate_unique
    {α : Type u}
    {L : Transformation α}
    (C D : HeightPeriodCertificate L) :
    C.height = D.height ∧ C.period = D.period := by
  exact ⟨height_eq_of_certificates C D, period_eq_of_certificates C D⟩

end MemoryMonoid
