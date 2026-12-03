import MemoryMonoid.Fibers

universe u

namespace MemoryMonoid

/-- Membership in the image of the `n`th iterate. -/
def ImageAt
    {α : Type u}
    (L : Transformation α)
    (n : Nat)
    (x : α) : Prop :=
  ∃ y, Transformation.iterate L n y = x

/-- The image chain has stabilized at stage `n`. -/
def ImageStableAt
    {α : Type u}
    (L : Transformation α)
    (n : Nat) : Prop :=
  ∀ x, ImageAt L n x ↔ ImageAt L (n + 1) x

/-- The transformation powers recur after transient height `h` with period
`p`. -/
def RecursAt
    {α : Type u}
    (L : Transformation α)
    (h p : Nat) : Prop :=
  Transformation.iterate L (h + p) = Transformation.iterate L h

/-- Later images lie inside earlier images. -/
theorem imageAt_succ_subset
    {α : Type u}
    (L : Transformation α)
    (n : Nat)
    {x : α}
    (hx : ImageAt L (n + 1) x) :
    ImageAt L n x := by
  rcases hx with ⟨y, hy⟩
  exact ⟨L y, hy⟩

/-- Any finite number of additional iterations can only shrink the image. -/
theorem imageAt_add_subset
    {α : Type u}
    (L : Transformation α)
    (n k : Nat)
    {x : α}
    (hx : ImageAt L (n + k) x) :
    ImageAt L n x := by
  induction k with
  | zero =>
      simpa using hx
  | succ k ih =>
      apply ih
      simpa [Nat.add_assoc] using imageAt_succ_subset L (n + k) hx

/-- A proof-carrying canonical height-period normal form. -/
structure HeightPeriodCertificate
    {α : Type u}
    (L : Transformation α) where
  height : Nat
  period : Nat
  period_pos : 0 < period
  image_stable : ImageStableAt L height
  recurrence : RecursAt L height period
  height_minimal : ∀ k, k < height → ¬ ImageStableAt L k
  period_minimal :
    ∀ p, 0 < p → p < period →
      Transformation.iterate L (height + p) ≠
        Transformation.iterate L height

/-- The eventual image attached to a certified height. -/
abbrev EventualImage
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :=
  {x : α // ImageAt L C.height x}

/-- Every point in the eventual image is fixed by the certified period. -/
theorem iterate_period_on_eventualImage
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (x : EventualImage C) :
    Transformation.iterate L C.period x.1 = x.1 := by
  rcases x.2 with ⟨y, hy⟩
  calc
    Transformation.iterate L C.period x.1 =
        Transformation.iterate L C.period
          (Transformation.iterate L C.height y) := by rw [hy]
    _ = Transformation.iterate L (C.height + C.period) y := by
      symm
      exact Transformation.iterate_add_apply L C.height C.period y
    _ = Transformation.iterate L C.height y := by
      exact congrFun C.recurrence y
    _ = x.1 := hy

/-- The certified period is a genuine recurrence law on the whole carrier. -/
theorem heightPeriod_recurrence
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    Transformation.iterate L (C.height + C.period) =
      Transformation.iterate L C.height :=
  C.recurrence

/-- Certified heights are unique because both are least image-stabilization
stages. -/
theorem height_eq_of_certificates
    {α : Type u}
    {L : Transformation α}
    (C D : HeightPeriodCertificate L) :
    C.height = D.height := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hlt
    exact C.height_minimal D.height hlt D.image_stable
  · apply Nat.le_of_not_gt
    intro hlt
    exact D.height_minimal C.height hlt C.image_stable

/-- Once the canonical heights agree, certified periods are unique because
both are least positive recurrences at that height. -/
theorem period_eq_of_certificates
    {α : Type u}
    {L : Transformation α}
    (C D : HeightPeriodCertificate L) :
    C.period = D.period := by
  have hh : C.height = D.height := height_eq_of_certificates C D
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hlt
    have hrec :
        Transformation.iterate L (C.height + D.period) =
          Transformation.iterate L C.height := by
      rw [hh]
      exact D.recurrence
    exact C.period_minimal D.period D.period_pos hlt hrec
  · apply Nat.le_of_not_gt
    intro hlt
    have hrec :
        Transformation.iterate L (D.height + C.period) =
          Transformation.iterate L D.height := by
      rw [← hh]
      exact C.recurrence
    exact D.period_minimal C.period C.period_pos hlt hrec

end MemoryMonoid
