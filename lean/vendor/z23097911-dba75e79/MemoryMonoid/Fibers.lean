import MemoryMonoid.Generated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace MemoryMonoid

universe u v w x y

open scoped BigOperators

/-- An action preserves the fibers of `π` exactly when it fixes the current
image pointwise. -/
def FiberPreserving
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (L : Transformation M) : Prop :=
  ∀ m, π (L m) = π m

@[simp] theorem fiberPreserving_identity
    {M : Type u}
    {Q : Type v}
    (π : M → Q) :
    FiberPreserving π Transformation.identity := by
  intro m
  rfl

theorem FiberPreserving.comp
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {before after : Transformation M}
    (hBefore : FiberPreserving π before)
    (hAfter : FiberPreserving π after) :
    FiberPreserving π (Transformation.comp after before) := by
  intro m
  change π (after (before m)) = π m
  rw [hAfter (before m), hBefore m]

/-- The fiber over one current quotient class. -/
abbrev CurrentFiber
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (q : Q) :=
  {m : M // π m = q}

/-- The direct product of all full transformation monoids on the current
fibers, represented as a dependent function family. -/
abbrev FiberActionFamily
    {M : Type u}
    {Q : Type v}
    (π : M → Q) :=
  (q : Q) → Transformation (CurrentFiber π q)

namespace FiberActionFamily

/-- Identity in the direct product of the full transformation monoids on the
current fibers. -/
def identity
    {M : Type u}
    {Q : Type v}
    (π : M → Q) :
    FiberActionFamily π :=
  fun _ => Transformation.identity

/-- Pointwise functional composition in the direct product. -/
def comp
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (after before : FiberActionFamily π) :
    FiberActionFamily π :=
  fun q => Transformation.comp (after q) (before q)

@[simp] theorem identity_apply
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (q : Q)
    (m : CurrentFiber π q) :
    identity π q m = m := by
  rfl

@[simp] theorem comp_apply
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (after before : FiberActionFamily π)
    (q : Q)
    (m : CurrentFiber π q) :
    comp after before q m = after q (before q m) := by
  rfl

@[simp] theorem identity_comp
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R : FiberActionFamily π) :
    comp (identity π) R = R := by
  funext q m
  rfl

@[simp] theorem comp_identity
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R : FiberActionFamily π) :
    comp R (identity π) = R := by
  funext q m
  rfl

@[simp] theorem comp_assoc
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R S U : FiberActionFamily π) :
    comp R (comp S U) = comp (comp R S) U := by
  funext q m
  rfl

end FiberActionFamily

/-- Restrict a fiber-preserving action to every current fiber. -/
def restrictToFibers
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L) :
    FiberActionFamily π :=
  fun _q m =>
    ⟨L m.1, (hL m.1).trans m.2⟩

/-- Assemble one action on the full carrier from a family of within-fiber
actions. -/
def assembleFromFibers
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R : FiberActionFamily π) :
    Transformation M :=
  fun m => (R (π m) ⟨m, rfl⟩).1

/-- Every assembled family preserves the declared fibers. -/
theorem assembleFromFibers_fiberPreserving
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R : FiberActionFamily π) :
    FiberPreserving π (assembleFromFibers R) := by
  intro m
  exact (R (π m) ⟨m, rfl⟩).2

/-- Restricting an assembled family recovers that family. -/
theorem restrict_assemble
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (R : FiberActionFamily π) :
    restrictToFibers
      (assembleFromFibers R)
      (assembleFromFibers_fiberPreserving R) = R := by
  funext q m
  rcases m with ⟨m, rfl⟩
  rfl

/-- Restriction preserves the identity action. -/
@[simp] theorem restrictToFibers_identity
    {M : Type u}
    {Q : Type v}
    (π : M → Q) :
    restrictToFibers
      (π := π)
      Transformation.identity
      (fiberPreserving_identity π) =
        FiberActionFamily.identity π := by
  funext q m
  apply Subtype.ext
  rfl

/-- Restriction preserves functional composition, pointwise on the fibers. -/
theorem restrictToFibers_comp
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {before after : Transformation M}
    (hBefore : FiberPreserving π before)
    (hAfter : FiberPreserving π after) :
    restrictToFibers
      (π := π)
      (Transformation.comp after before)
      (FiberPreserving.comp hBefore hAfter) =
        FiberActionFamily.comp
          (restrictToFibers after hAfter)
          (restrictToFibers before hBefore) := by
  funext q m
  apply Subtype.ext
  rfl

/-- Assembling the restrictions of a fiber-preserving action recovers the
original action. -/
theorem assemble_restrict
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    (L : Transformation M)
    (hL : FiberPreserving π L) :
    assembleFromFibers (restrictToFibers L hL) = L := by
  funext m
  rfl

/-- The full monoid of fiber-preserving transformations is exactly the direct
product of the transformation monoids on the fibers. -/
def fiberActionEquiv
    {M : Type u}
    {Q : Type v}
    (π : M → Q) :
    Equiv {L : Transformation M // FiberPreserving π L} (FiberActionFamily π) where
  toFun := fun L => restrictToFibers L.1 L.2
  invFun := fun R => ⟨assembleFromFibers R, assembleFromFibers_fiberPreserving R⟩
  left_inv := by
    intro L
    apply Subtype.ext
    exact assemble_restrict L.1 L.2
  right_inv := by
    intro R
    exact restrict_assemble R

/-- The exact finite cardinality of the full fiber-preserving transformation
monoid is the product of the cardinalities of the full transformation monoids
on the actual subtype fibers. -/
theorem fiberPreservingTransformation_card
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [Fintype Q]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    [DecidablePred (FiberPreserving π)] :
    Fintype.card {L : Transformation M // FiberPreserving π L} =
      ∏ q : Q,
        (Fintype.card (CurrentFiber π q)) ^
          (Fintype.card (CurrentFiber π q)) := by
  classical
  calc
    Fintype.card {L : Transformation M // FiberPreserving π L} =
        Fintype.card (FiberActionFamily π) :=
      Fintype.card_congr (fiberActionEquiv π)
    _ = ∏ q : Q, Fintype.card (Transformation (CurrentFiber π q)) :=
      Fintype.card_pi
    _ = ∏ q : Q,
          (Fintype.card (CurrentFiber π q)) ^
            (Fintype.card (CurrentFiber π q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact Fintype.card_fun

/-- Restriction to all fibers is faithful. -/
theorem restrictToFibers_injective
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {L K : Transformation M}
    (hL : FiberPreserving π L)
    (hK : FiberPreserving π K)
    (hEqual : restrictToFibers L hL = restrictToFibers K hK) :
    L = K := by
  funext m
  have hAtFiber := congrFun (congrFun hEqual (π m)) ⟨m, rfl⟩
  exact congrArg Subtype.val hAtFiber

/-- Every semantic memory action preserves the comparison map from predictive
to current quotient. -/
theorem fullMemoryAction_fiberPreserving
    (T : RouteTransportContract)
    {i : T.Interface}
    {L : Transformation (PredictiveQuotient T i)}
    (hL : FullMemoryAction T i L) :
    FiberPreserving (predictiveToCurrent T) L := by
  rcases hL with ⟨loop, hCurrent, rfl⟩
  intro m
  exact predictiveToCurrent_loopAction_eq T hCurrent m

/-- Semantic memory actions as a proof-carrying carrier. -/
abbrev MemoryAction
    (T : RouteTransportContract)
    (i : T.Interface) :=
  {L : Transformation (PredictiveQuotient T i) // FullMemoryAction T i L}

/-- Identity in the proof-carrying semantic memory-action carrier. -/
def memoryActionIdentity
    (T : RouteTransportContract)
    (i : T.Interface) :
    MemoryAction T i :=
  ⟨Transformation.identity, fullMemoryAction_identity T i⟩

/-- Functional composition in the proof-carrying semantic memory-action
carrier. -/
def memoryActionComp
    (T : RouteTransportContract)
    {i : T.Interface}
    (after before : MemoryAction T i) :
    MemoryAction T i :=
  ⟨Transformation.comp after.1 before.1,
    FullMemoryAction.comp T before.2 after.2⟩

/-- Restriction embeds the semantic memory monoid into the product of the full
transformation monoids on current fibers. -/
def memoryFiberRepresentation
    (T : RouteTransportContract)
    (i : T.Interface) :
    {L : Transformation (PredictiveQuotient T i) // FullMemoryAction T i L} →
      FiberActionFamily (predictiveToCurrent T (i := i)) :=
  fun L => restrictToFibers L.1 (fullMemoryAction_fiberPreserving T L.2)

@[simp] theorem memoryFiberRepresentation_identity
    (T : RouteTransportContract)
    (i : T.Interface) :
    memoryFiberRepresentation T i (memoryActionIdentity T i) =
      FiberActionFamily.identity (predictiveToCurrent T (i := i)) := by
  funext q m
  apply Subtype.ext
  rfl

/-- The fiber restriction representation is a homomorphism for functional
composition. -/
theorem memoryFiberRepresentation_comp
    (T : RouteTransportContract)
    {i : T.Interface}
    (after before : MemoryAction T i) :
    memoryFiberRepresentation T i (memoryActionComp T after before) =
      FiberActionFamily.comp
        (memoryFiberRepresentation T i after)
        (memoryFiberRepresentation T i before) := by
  funext q m
  apply Subtype.ext
  rfl

theorem memoryFiberRepresentation_injective
    (T : RouteTransportContract)
    (i : T.Interface) :
    Function.Injective (memoryFiberRepresentation T i) := by
  intro L K hEqual
  apply Subtype.ext
  exact restrictToFibers_injective
    (fullMemoryAction_fiberPreserving T L.2)
    (fullMemoryAction_fiberPreserving T K.2)
    hEqual

/-- Flatness of the comparison map. -/
def Flat
    {M : Type u}
    {Q : Type v}
    (π : M → Q) : Prop :=
  Function.Injective π

/-- Any fiber-preserving action at a flat interface is identity. -/
theorem FiberPreserving.eq_identity_of_flat
    {M : Type u}
    {Q : Type v}
    {π : M → Q}
    {L : Transformation M}
    (hFlat : Flat π)
    (hL : FiberPreserving π L) :
    L = Transformation.identity := by
  funext m
  apply hFlat
  simpa only [Transformation.identity_apply] using hL m

/-- The full semantic memory monoid is trivial at a flat interface. -/
theorem flat_implies_trivial_fullMemoryMonoid
    (T : RouteTransportContract)
    (i : T.Interface)
    (hFlat : Flat (predictiveToCurrent T (i := i))) :
    TransformationMonoid.Trivial (fullMemoryMonoid T i) := by
  intro L hMemory
  exact FiberPreserving.eq_identity_of_flat hFlat
    (fullMemoryAction_fiberPreserving T hMemory)

/-- A nonidentity memory action proves that the interface is nonflat. -/
theorem active_fullMemoryMonoid_implies_nonflat
    (T : RouteTransportContract)
    (i : T.Interface)
    (hActive : TransformationMonoid.Active (fullMemoryMonoid T i)) :
    ¬ Flat (predictiveToCurrent T (i := i)) := by
  intro hFlat
  rcases hActive with ⟨L, hMemory, hNonidentity⟩
  exact hNonidentity
    (FiberPreserving.eq_identity_of_flat hFlat
      (fullMemoryAction_fiberPreserving T hMemory))

/-- Complete MM-T2 conclusion, including the exact finite product
cardinality in addition to the semantic memory-action embedding. -/
structure FiberPreservationProductConclusion
    (T : RouteTransportContract)
    (i : T.Interface) where
  semanticFiberPreserving : ∀ L, FullMemoryAction T i L →
    FiberPreserving (predictiveToCurrent T) L
  representationFaithful : Function.Injective (memoryFiberRepresentation T i)
  flatTrivial : Flat (predictiveToCurrent T (i := i)) →
    TransformationMonoid.Trivial (fullMemoryMonoid T i)
  activeNonflat : TransformationMonoid.Active (fullMemoryMonoid T i) →
    ¬ Flat (predictiveToCurrent T (i := i))
  finiteFiberProductCardinality : ∀
      {M : Type u} {Q : Type v}
      [Fintype M] [Fintype Q] [DecidableEq M] [DecidableEq Q]
      (π : M → Q) [DecidablePred (FiberPreserving π)],
      Fintype.card {L : Transformation M // FiberPreserving π L} =
        ∏ q : Q,
          (Fintype.card (CurrentFiber π q)) ^
            (Fintype.card (CurrentFiber π q))

/-- MM-T2: every semantic memory action is fiberwise and embeds faithfully,
while the full finite fiber-preserving monoid has the exact product
cardinality. -/
noncomputable def MM_T2_fiber_preservation_and_product_embedding
    (T : RouteTransportContract)
    (i : T.Interface) : FiberPreservationProductConclusion T i where
  semanticFiberPreserving := fun _ hL => fullMemoryAction_fiberPreserving T hL
  representationFaithful := memoryFiberRepresentation_injective T i
  flatTrivial := flat_implies_trivial_fullMemoryMonoid T i
  activeNonflat := active_fullMemoryMonoid_implies_nonflat T i
  finiteFiberProductCardinality := fiberPreservingTransformation_card

end MemoryMonoid
