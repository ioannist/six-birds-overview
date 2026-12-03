import MemoryMonoid.LocalGroups

universe u v

namespace MemoryMonoid

/-- The five exact interface classes landed by MM-T6. -/
inductive MemoryClass where
  | flat
  | inert
  | aperiodicActive
  | transientlyGroupBearing
  | kernelCoherent
  deriving DecidableEq, Repr

/-- Data needed to classify one finite memory monoid.  `flat` refers to the
predictive-to-current comparison; the remaining predicates refer to the action
monoid and its minimum-rank data. -/
structure MemoryTaxonomyData
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α)
    (D : MinimumRankData S) where
  flat : Prop
  flat_implies_trivial : flat → TransformationMonoid.Trivial S

/-- Semantic meaning of each taxonomy branch.  The explicit negative clauses
make the five statuses pairwise disjoint. -/
def MemoryClassHolds
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (P : MemoryTaxonomyData S D) :
    MemoryClass → Prop
  | .flat => P.flat
  | .inert => ¬ P.flat ∧ TransformationMonoid.Trivial S
  | .aperiodicActive =>
      ¬ P.flat ∧
      ¬ TransformationMonoid.Trivial S ∧
      Aperiodic S
  | .transientlyGroupBearing =>
      ¬ P.flat ∧
      ¬ TransformationMonoid.Trivial S ∧
      ¬ Aperiodic S ∧
      HasPeriodicElement S ∧
      ¬ HasMinimumRankPeriodicElement D
  | .kernelCoherent =>
      ¬ P.flat ∧
      ¬ TransformationMonoid.Trivial S ∧
      ¬ Aperiodic S ∧
      HasMinimumRankPeriodicElement D

/-- Deterministic classifier following the frozen decision order. -/
noncomputable def memoryClassOf
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (P : MemoryTaxonomyData S D) : MemoryClass := by
  classical
  exact
    if P.flat then .flat
    else if TransformationMonoid.Trivial S then .inert
    else if Aperiodic S then .aperiodicActive
    else if HasMinimumRankPeriodicElement D then .kernelCoherent
    else .transientlyGroupBearing

/-- The classifier always lands in the semantic branch it names. -/
theorem memoryClassOf_holds
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (P : MemoryTaxonomyData S D) :
    MemoryClassHolds P (memoryClassOf P) := by
  classical
  unfold memoryClassOf
  by_cases hFlat : P.flat
  · simp [hFlat, MemoryClassHolds]
  · by_cases hTrivial : TransformationMonoid.Trivial S
    · simp [hFlat, hTrivial, MemoryClassHolds]
    · by_cases hAperiodic : Aperiodic S
      · simp [hFlat, hTrivial, hAperiodic, MemoryClassHolds]
      · by_cases hKernel : HasMinimumRankPeriodicElement D
        · simp [hFlat, hTrivial, hAperiodic, hKernel, MemoryClassHolds]
        · have hPeriodic : HasPeriodicElement S := by
            by_contra hNo
            exact hAperiodic ((aperiodic_iff_not_hasPeriodicElement S).2 hNo)
          simp [hFlat, hTrivial, hAperiodic, hKernel, hPeriodic,
            MemoryClassHolds]

/-- No other taxonomy branch can hold once the deterministic classifier has
selected one. -/
theorem memoryClassHolds_eq_classified
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (P : MemoryTaxonomyData S D)
    {c : MemoryClass}
    (hc : MemoryClassHolds P c) :
    c = memoryClassOf P := by
  classical
  unfold memoryClassOf
  by_cases hFlat : P.flat
  · simp [hFlat]
    cases c with
    | flat => rfl
    | inert => exact False.elim (hc.1 hFlat)
    | aperiodicActive => exact False.elim (hc.1 hFlat)
    | transientlyGroupBearing => exact False.elim (hc.1 hFlat)
    | kernelCoherent => exact False.elim (hc.1 hFlat)
  · by_cases hTrivial : TransformationMonoid.Trivial S
    · simp [hFlat, hTrivial]
      cases c with
      | flat => exact False.elim (hFlat hc)
      | inert => rfl
      | aperiodicActive => exact False.elim (hc.2.1 hTrivial)
      | transientlyGroupBearing => exact False.elim (hc.2.1 hTrivial)
      | kernelCoherent => exact False.elim (hc.2.1 hTrivial)
    · by_cases hAperiodic : Aperiodic S
      · simp [hFlat, hTrivial, hAperiodic]
        cases c with
        | flat => exact False.elim (hFlat hc)
        | inert => exact False.elim (hTrivial hc.2)
        | aperiodicActive => rfl
        | transientlyGroupBearing => exact False.elim (hc.2.2.1 hAperiodic)
        | kernelCoherent => exact False.elim (hc.2.2.1 hAperiodic)
      · by_cases hKernel : HasMinimumRankPeriodicElement D
        · simp [hFlat, hTrivial, hAperiodic, hKernel]
          cases c with
          | flat => exact False.elim (hFlat hc)
          | inert => exact False.elim (hTrivial hc.2)
          | aperiodicActive => exact False.elim (hAperiodic hc.2.2)
          | transientlyGroupBearing => exact False.elim (hc.2.2.2.2 hKernel)
          | kernelCoherent => rfl
        · simp [hFlat, hTrivial, hAperiodic, hKernel]
          cases c with
          | flat => exact False.elim (hFlat hc)
          | inert => exact False.elim (hTrivial hc.2)
          | aperiodicActive => exact False.elim (hAperiodic hc.2.2)
          | transientlyGroupBearing => rfl
          | kernelCoherent => exact False.elim (hKernel hc.2.2.2)

/-- Complete MM-T6 conclusion: restrictions form the actual induced fiber
monoids, global periodicity is detected on a nonempty fiber, global
aperiodicity is exactly fiberwise aperiodicity, and the five-class taxonomy is
exhaustive and disjoint. -/
structure AperiodicityTaxonomyConclusion
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (D : MinimumRankData S)
    (P : MemoryTaxonomyData S D) where
  restrictionIdentity :
    restrictToFibers
        (π := π) Transformation.identity (fiberPreserving_identity π) =
      FiberActionFamily.identity π
  restrictionComposition :
    ∀ {before after : Transformation M}
      (hBefore : FiberPreserving π before)
      (hAfter : FiberPreserving π after),
      restrictToFibers
          (π := π) (Transformation.comp after before)
          (FiberPreserving.comp hBefore hAfter) =
        FiberActionFamily.comp
          (restrictToFibers after hAfter)
          (restrictToFibers before hBefore)
  restrictionAdmitted : ∀ (L : AdmittedAction S) (q : Q),
    (inducedFiberMonoid π S hPreserve q).Mem
      (restrictToFiber L.1 (hPreserve L.1 L.2) q)
  periodicFiber :
    HasPeriodicElement S ↔
      ∃ q, Nonempty (CurrentFiber π q) ∧
        HasPeriodicElement (inducedFiberMonoid π S hPreserve q)
  fiberwiseAperiodic :
    Aperiodic S ↔ ConcreteFiberwiseAperiodic π S hPreserve
  taxonomy : ∃! c, MemoryClassHolds P c

/-- MM-T6 is derived from actual subtype restrictions; it requires no
caller-supplied aperiodicity bridge. -/
noncomputable def MM_T6_aperiodicity_and_five_class_interface_taxonomy
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (D : MinimumRankData S)
    (P : MemoryTaxonomyData S D) :
    AperiodicityTaxonomyConclusion π S hPreserve D P where
  restrictionIdentity := restrictToFibers_identity π
  restrictionComposition := restrictToFibers_comp
  restrictionAdmitted := by
    intro L q
    exact restrictToFiber_mem_inducedFiberMonoid hPreserve L.2 q
  periodicFiber :=
    hasPeriodicElement_iff_exists_inducedFiber_periodic π S hPreserve
  fiberwiseAperiodic := aperiodic_iff_concrete_fiberwise π S hPreserve
  taxonomy := by
    refine ⟨memoryClassOf P, memoryClassOf_holds P, ?_⟩
    intro c hc
    exact memoryClassHolds_eq_classified P hc

/-- Taxonomy input determined by the actual predictive-to-current map. -/
def canonicalTaxonomy
    {M : Type u} {Q : Type v}
    [Fintype M] [DecidableEq M]
    (π : M → Q) (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (D : MinimumRankData S) : MemoryTaxonomyData S D where
  flat := Flat π
  flat_implies_trivial := by
    intro hFlat L hL
    exact FiberPreserving.eq_identity_of_flat hFlat (hPreserve L hL)

/-- The classification uses the comparison map and computes minimum-rank data. -/
noncomputable def derivedMemoryClass
    {M : Type u} {Q : Type v}
    [Fintype M] [DecidableEq M]
    (π : M → Q) (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) : MemoryClass :=
  memoryClassOf (canonicalTaxonomy π S hPreserve (finiteMinimumRankData S))

theorem derivedMemoryClass_unique
    {M : Type u} {Q : Type v}
    [Fintype M] [DecidableEq M]
    (π : M → Q) (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) :
    ∃! c, MemoryClassHolds
      (canonicalTaxonomy π S hPreserve (finiteMinimumRankData S)) c := by
  let P := canonicalTaxonomy π S hPreserve (finiteMinimumRankData S)
  exact ⟨memoryClassOf P, memoryClassOf_holds P,
    fun _ hc => memoryClassHolds_eq_classified P hc⟩

/-- A flat comparison cannot be classified as inert, even for identity-only actions. -/
theorem derivedMemoryClass_flat_not_inert
    {M : Type u} {Q : Type v}
    [Fintype M] [DecidableEq M]
    (π : M → Q) (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (hFlat : Flat π) :
    derivedMemoryClass π S hPreserve ≠ .inert := by
  classical
  simp [derivedMemoryClass, memoryClassOf, canonicalTaxonomy, hFlat]

end MemoryMonoid
