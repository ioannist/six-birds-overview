import MemoryMonoid.Rank
import Lean.Elab.Tactic.Omega

universe u v

namespace MemoryMonoid

/-- A monoid element whose certified eventual period is nontrivial. -/
def PeriodicElement
    {α : Type u}
    (S : TransformationMonoid α)
    (L : Transformation α) : Prop :=
  S.Mem L ∧ ∃ C : HeightPeriodCertificate L, 1 < C.period

/-- The monoid contains at least one periodic element.  In the finite
transformation setting MM-T5 identifies this with the existence of a
nontrivial local subgroup. -/
def HasPeriodicElement
    {α : Type u}
    (S : TransformationMonoid α) : Prop :=
  ∃ L, PeriodicElement S L

/-- A finite transformation monoid is aperiodic when every certified element
has eventual period one. -/
def Aperiodic
    {α : Type u}
    (S : TransformationMonoid α) : Prop :=
  ∀ L, S.Mem L → ∀ C : HeightPeriodCertificate L, C.period = 1

/-- Aperiodicity is exactly the absence of a certified periodic element. -/
theorem aperiodic_iff_not_hasPeriodicElement
    {α : Type u}
    (S : TransformationMonoid α) :
    Aperiodic S ↔ ¬ HasPeriodicElement S := by
  constructor
  · intro hA hPeriodic
    rcases hPeriodic with ⟨L, hMem, C, hPeriod⟩
    have hOne := hA L hMem C
    omega
  · intro hNo L hMem C
    by_contra hNotOne
    have hGreater : 1 < C.period := by
      have hPos := C.period_pos
      omega
    exact hNo ⟨L, hMem, C, hGreater⟩

/-- Any periodic element is a nonidentity admitted action. -/
theorem hasPeriodicElement_implies_active
    {α : Type u}
    (S : TransformationMonoid α)
    (hPeriodic : HasPeriodicElement S) :
    TransformationMonoid.Active S := by
  rcases hPeriodic with ⟨L, hMem, C, hPeriod⟩
  refine ⟨L, hMem, ?_⟩
  intro hIdentity
  subst L
  have hRecurrence := C.recurrence
  have hOne : C.period = 1 := by
    by_contra hNotOne
    have hGreater : 1 < C.period := by
      have hPos := C.period_pos
      omega
    have hEq :
        Transformation.iterate (Transformation.identity : Transformation α)
          (C.height + 1) =
        Transformation.iterate Transformation.identity C.height := by
      funext x
      rfl
    exact C.period_minimal 1 (by omega) hGreater hEq
  omega

/-- A trivial monoid is aperiodic. -/
theorem trivial_implies_aperiodic
    {α : Type u}
    (S : TransformationMonoid α)
    (hTrivial : TransformationMonoid.Trivial S) :
    Aperiodic S := by
  intro L hMem C
  have hIdentity := hTrivial L hMem
  subst L
  by_contra hNotOne
  have hGreater : 1 < C.period := by
    have hPos := C.period_pos
    omega
  have hEq :
      Transformation.iterate (Transformation.identity : Transformation α)
        (C.height + 1) =
      Transformation.iterate Transformation.identity C.height := by
    funext x
    rfl
  exact C.period_minimal 1 (by omega) hGreater hEq

/-- Restriction of one fiber-preserving transformation to one actual subtype
fiber. -/
abbrev restrictToFiber
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L)
    (q : Q) : Transformation (CurrentFiber π q) :=
  restrictToFibers L hL q

/-- The transformation monoid induced on one actual fiber by the admitted
global fiber-preserving transformations. -/
def inducedFiberMonoid
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (q : Q) : TransformationMonoid (CurrentFiber π q) where
  Mem := fun K => ∃ L : AdmittedAction S,
    K = restrictToFiber L.1 (hPreserve L.1 L.2) q
  identity_mem := by
    refine ⟨⟨Transformation.identity, S.identity_mem⟩, ?_⟩
    funext x
    apply Subtype.ext
    rfl
  comp_mem := by
    intro before after hBefore hAfter
    rcases hBefore with ⟨L, rfl⟩
    rcases hAfter with ⟨K, rfl⟩
    refine ⟨⟨Transformation.comp K.1 L.1, S.comp_mem L.2 K.2⟩, ?_⟩
    funext x
    apply Subtype.ext
    rfl

/-- The actual restriction of every admitted global element is admitted in
the induced fiber monoid. -/
theorem restrictToFiber_mem_inducedFiberMonoid
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {S : TransformationMonoid M}
    (hPreserve : FiberPreservingMonoid π S)
    {L : Transformation M}
    (hL : S.Mem L)
    (q : Q) :
    (inducedFiberMonoid π S hPreserve q).Mem
      (restrictToFiber L (hPreserve L hL) q) :=
  ⟨⟨L, hL⟩, rfl⟩

/-- Fiber preservation is inherited by every iterate. -/
theorem FiberPreserving.iterate
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {L : Transformation M}
    (hL : FiberPreserving π L)
    (n : Nat) :
    FiberPreserving π (Transformation.iterate L n) := by
  induction n with
  | zero => exact fiberPreserving_identity π
  | succ n ih => exact FiberPreserving.comp hL ih

/-- Iterating an actual restriction agrees pointwise with restricting the
global iterate. -/
theorem restrictToFiber_iterate_val
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L)
    (q : Q)
    (n : Nat)
    (x : CurrentFiber π q) :
    (Transformation.iterate (restrictToFiber L hL q) n x).1 =
      Transformation.iterate L n x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [Transformation.iterate_succ_apply]
      exact ih (restrictToFiber L hL q x)

/-- Image membership on an invariant subtype fiber is exactly global image
membership of its underlying point. -/
theorem restrictToFiber_imageAt_iff
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L)
    (q : Q)
    (n : Nat)
    (x : CurrentFiber π q) :
    ImageAt (restrictToFiber L hL q) n x ↔ ImageAt L n x.1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.1, by
      have := congrArg Subtype.val hy
      simpa only [restrictToFiber_iterate_val] using this⟩
  · rintro ⟨y, hy⟩
    have hFiber : π y = q := by
      have hIterate := hL.iterate n y
      rw [hy] at hIterate
      exact hIterate.symm.trans x.2
    refine ⟨⟨y, hFiber⟩, ?_⟩
    apply Subtype.ext
    simpa only [restrictToFiber_iterate_val] using hy

/-- A global image plateau restricts to an image plateau on every actual
fiber. -/
theorem restrictToFiber_imageStableAt
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L)
    (q : Q)
    {height : Nat}
    (hStable : ImageStableAt L height) :
    ImageStableAt (restrictToFiber L hL q) height := by
  intro x
  rw [restrictToFiber_imageAt_iff, restrictToFiber_imageAt_iff]
  exact hStable x.1

/-- Every global recurrence restricts to a recurrence on every actual fiber. -/
theorem restrictToFiber_recursAt
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L)
    (q : Q)
    {height period : Nat}
    (hRecurs : RecursAt L height period) :
    RecursAt (restrictToFiber L hL q) height period := by
  unfold RecursAt
  funext x
  apply Subtype.ext
  simp only [restrictToFiber_iterate_val]
  exact congrFun hRecurs x.1

/-- A certified period-one recurrence persists at every later height. -/
theorem recursAt_one_of_certificate_of_height_le
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (hPeriod : C.period = 1)
    {height : Nat}
    (hHeight : C.height ≤ height) :
    RecursAt L height 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hHeight
  clear hHeight
  induction k with
  | zero => simpa [hPeriod] using C.recurrence
  | succ k ih =>
      unfold RecursAt at ih ⊢
      calc
        Transformation.iterate L (C.height + (k + 1) + 1) =
            Transformation.iterate L ((C.height + k + 1) + 1) := by
              apply congrArg (Transformation.iterate L)
              omega
        _ =
            Transformation.comp
              (Transformation.iterate L (C.height + k + 1)) L := by
                rw [← Transformation.iterate_succ]
        _ = Transformation.comp
              (Transformation.iterate L (C.height + k)) L := by rw [ih]
        _ = Transformation.iterate L (C.height + k + 1) := by
              rw [Transformation.iterate_succ]
        _ = Transformation.iterate L (C.height + (k + 1)) := by
              apply congrArg (Transformation.iterate L)
              omega

/-- A period-above-one global element has a period-above-one restriction on
some nonempty actual fiber, and every periodic induced restriction comes from
an admitted global element which is itself periodic. -/
theorem hasPeriodicElement_iff_exists_inducedFiber_periodic
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) :
    HasPeriodicElement S ↔
      ∃ q, Nonempty (CurrentFiber π q) ∧
        HasPeriodicElement (inducedFiberMonoid π S hPreserve q) := by
  classical
  constructor
  · rintro ⟨L, hL, C, hPeriod⟩
    by_contra hNoFiber
    push_neg at hNoFiber
    have hRecursOne : RecursAt L C.height 1 := by
      unfold RecursAt
      funext x
      let q := π x
      let R := restrictToFiber L (hPreserve L hL) q
      let CR := finiteHeightPeriodCertificate R
      have hCRStable : ImageStableAt R C.height :=
        restrictToFiber_imageStableAt L (hPreserve L hL) q C.image_stable
      have hHeight : CR.height ≤ C.height := by
        apply Nat.le_of_not_gt
        intro hlt
        exact CR.height_minimal C.height hlt hCRStable
      have hCROne : CR.period = 1 := by
        by_contra hNe
        have hGt : 1 < CR.period := by
          have := CR.period_pos
          omega
        have hPeriodicR :
            HasPeriodicElement (inducedFiberMonoid π S hPreserve q) :=
          ⟨R, restrictToFiber_mem_inducedFiberMonoid hPreserve hL q,
            CR, hGt⟩
        exact hNoFiber q ⟨x, rfl⟩ hPeriodicR
      have hRestricted :=
        recursAt_one_of_certificate_of_height_le CR hCROne hHeight
      have hAt := congrFun hRestricted (⟨x, rfl⟩ : CurrentFiber π q)
      have hVal := congrArg Subtype.val hAt
      dsimp [R] at hVal
      simpa only [restrictToFiber_iterate_val] using hVal
    exact C.period_minimal 1 (by omega) hPeriod hRecursOne
  · rintro ⟨q, hNonempty, K, hK, CK, hPeriod⟩
    rcases hK with ⟨L, rfl⟩
    let C := finiteHeightPeriodCertificate L.1
    have hRestrictedRecurrence :
        RecursAt (restrictToFiber L.1 (hPreserve L.1 L.2) q)
          C.height C.period :=
      restrictToFiber_recursAt L.1 (hPreserve L.1 L.2) q C.recurrence
    have hDvd : CK.period ∣ C.period :=
      certificate_period_dvd_of_recursAt CK hRestrictedRecurrence
    have hGlobalPeriod : 1 < C.period := by
      by_contra hNot
      have hOne : C.period = 1 := by
        have := C.period_pos
        omega
      rw [hOne] at hDvd
      have hCKOne := Nat.eq_one_of_dvd_one hDvd
      omega
    exact ⟨L.1, L.2, C, hGlobalPeriod⟩

/-- Aperiodicity on every actual induced fiber monoid. -/
def ConcreteFiberwiseAperiodic
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) : Prop :=
  ∀ q, Aperiodic (inducedFiberMonoid π S hPreserve q)

/-- Global aperiodicity is equivalent to aperiodicity on every actual subtype
fiber; no caller-supplied bridge or arbitrary fiber predicate is involved. -/
theorem aperiodic_iff_concrete_fiberwise
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) :
    Aperiodic S ↔ ConcreteFiberwiseAperiodic π S hPreserve := by
  rw [aperiodic_iff_not_hasPeriodicElement,
    hasPeriodicElement_iff_exists_inducedFiber_periodic π S hPreserve]
  constructor
  · intro hNo q
    rw [aperiodic_iff_not_hasPeriodicElement]
    intro hPeriodic
    have hNonempty : Nonempty (CurrentFiber π q) := by
      rcases hasPeriodicElement_implies_active
          (inducedFiberMonoid π S hPreserve q) hPeriodic with
        ⟨K, hK, hNe⟩
      by_contra hEmpty
      apply hNe
      funext x
      exact (hEmpty ⟨x⟩).elim
    exact hNo ⟨q, hNonempty, hPeriodic⟩
  · intro hFibers hExists
    rcases hExists with ⟨q, hNonempty, hPeriodic⟩
    exact ((aperiodic_iff_not_hasPeriodicElement
      (inducedFiberMonoid π S hPreserve q)).1 (hFibers q)) hPeriodic

end MemoryMonoid
