import SixBirdsSAU.Framework.Core
import Mathlib.Data.Set.Function

/-!
Distinctions declared in a theory package must factor through its actual lens.
The full family is exactly the pullbacks of subsets of the lens image; weaker
declared families require only inclusion in that family. No injectivity or
finiteness assumption is needed for these representation laws.
-/

namespace SixBirdsSAU.Framework.LensDistinctions

def Representable (lens : Z → O) (distinction : Z → Prop) : Prop :=
  ∃ visible : O → Prop, ∀ z, distinction z ↔ visible (lens z)

def FiberConstant (lens : Z → O) (distinction : Z → Prop) : Prop :=
  ∀ x y, lens x = lens y → (distinction x ↔ distinction y)

theorem representable_iff_fiber_constant (lens : Z → O) (distinction : Z → Prop) :
    Representable lens distinction ↔ FiberConstant lens distinction := by
  constructor
  · rintro ⟨visible, reads⟩ x y same
    exact (reads x).trans ((same ▸ reads y).symm)
  · intro constantOnFibers
    refine ⟨fun o => ∃ z, lens z = o ∧ distinction z, ?_⟩
    intro z
    constructor
    · intro proof
      exact ⟨z, rfl, proof⟩
    · rintro ⟨w, same, proof⟩
      exact (constantOnFibers w z same).mp proof

/-- The literal source pullback family uses subsets of the actual lens image. -/
def FullContent (lens : Z → O) (distinction : Z → Prop) : Prop :=
  ∃ subset : Set (Set.range lens), ∀ z,
    distinction z ↔ (⟨lens z, ⟨z, rfl⟩⟩ : Set.range lens) ∈ subset

theorem full_content_iff_representable (lens : Z → O) (distinction : Z → Prop) :
    FullContent lens distinction ↔ Representable lens distinction := by
  constructor
  · rintro ⟨subset, reads⟩
    refine ⟨fun o => ∃ h : o ∈ Set.range lens, (⟨o, h⟩ : Set.range lens) ∈ subset, ?_⟩
    intro z
    constructor
    · intro proof
      exact ⟨⟨z, rfl⟩, (reads z).mp proof⟩
    · rintro ⟨h, member⟩
      exact (reads z).mpr member
  · rintro ⟨visible, reads⟩
    exact ⟨{o | visible o.val}, reads⟩

theorem full_content_iff_fiber_constant (lens : Z → O) (distinction : Z → Prop) :
    FullContent lens distinction ↔ FiberConstant lens distinction :=
  (full_content_iff_representable lens distinction).trans
    (representable_iff_fiber_constant lens distinction)

def fullPackage {Z : Type u} {O : Type v} {C : Type w}
    (lens : Z → O) (completion : Z → C) (audit : C → Prop) : TheoryPackage where
  Carrier := Z
  Observation := O
  Completion := C
  lens := lens
  expressiveContent := FullContent lens
  expressiveSound := fun distinction => (full_content_iff_representable lens distinction).mp
  completion := completion
  auditFunctional := audit

def weakerPackage {Z : Type u} {O : Type v} {C : Type w}
    (lens : Z → O) (family : (Z → Prop) → Prop)
    (sound : ∀ distinction, family distinction → FullContent lens distinction)
    (completion : Z → C) (audit : C → Prop) : TheoryPackage where
  Carrier := Z
  Observation := O
  Completion := C
  lens := lens
  expressiveContent := family
  expressiveSound := fun distinction proof =>
    (full_content_iff_representable lens distinction).mp (sound distinction proof)
  completion := completion
  auditFunctional := audit

theorem declared_content_fiber_constant (T : TheoryPackage) (distinction : T.Carrier → Prop)
    (declared : T.expressiveContent distinction) : FiberConstant T.lens distinction :=
  (representable_iff_fiber_constant T.lens distinction).mp (T.expressiveSound distinction declared)

theorem declared_content_full (T : TheoryPackage) (distinction : T.Carrier → Prop)
    (declared : T.expressiveContent distinction) : FullContent T.lens distinction :=
  (full_content_iff_representable T.lens distinction).mpr (T.expressiveSound distinction declared)

/-- A split distinction cannot be declared at a lens that merges its witnesses. -/
theorem split_distinction_excluded (T : TheoryPackage) (distinction : T.Carrier → Prop)
    (x y : T.Carrier) (same : T.lens x = T.lens y)
    (yes : distinction x) (no : ¬ distinction y) : ¬ T.expressiveContent distinction := by
  intro declared
  exact no ((declared_content_fiber_constant T distinction declared x y same).mp yes)

theorem injective_lens_full (lens : Z → O) (injective : Function.Injective lens)
    (distinction : Z → Prop) : FullContent lens distinction := by
  apply (full_content_iff_fiber_constant lens distinction).mpr
  intro x y same
  rw [injective same]

theorem empty_carrier_full (lens : Empty → O) (distinction : Empty → Prop) :
    FullContent lens distinction := by
  apply (full_content_iff_fiber_constant lens distinction).mpr
  intro x
  exact Empty.elim x

def blindLens : Bool → Unit := fun _ => ()

def booleanDistinction (b : Bool) : Prop := b = true

theorem blind_distinction_not_representable : ¬ Representable blindLens booleanDistinction := by
  rintro ⟨visible, reads⟩
  have yes : visible () := (reads true).mp rfl
  have falseEquality : false = true := (reads false).mpr yes
  cases falseEquality

theorem blind_distinction_not_full : ¬ FullContent blindLens booleanDistinction :=
  fun full => blind_distinction_not_representable ((full_content_iff_representable _ _).mp full)

theorem false_family_cannot_be_declared :
    ¬ ∃ T : TheoryPackage, T.Carrier = Bool ∧ T.Observation = Unit ∧
      T.expressiveContent = (fun _ => True) := by
  rintro ⟨T, carrier, observation, content⟩
  cases T with
  | mk Z O C lens family sound completion audit =>
    dsimp at carrier observation content
    subst Z
    subst O
    have reads := sound booleanDistinction (content ▸ True.intro)
    obtain ⟨visible, agrees⟩ := reads
    have unique : lens false = lens true := Subsingleton.elim _ _
    have yes := (agrees true).mp rfl
    have no : false = true := (agrees false).mpr (unique ▸ yes)
    cases no

end SixBirdsSAU.Framework.LensDistinctions
