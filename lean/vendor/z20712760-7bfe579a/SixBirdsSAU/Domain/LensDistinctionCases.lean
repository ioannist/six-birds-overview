import SixBirdsSAU.Framework.LensDistinctions
import SixBirdsSAU.Cases.Imaginary

/-!
Full and genuinely weaker distinction families on actual finite lenses.
The imaginary real-shadow lens records lower distinctions but excludes a
quarter-turn distinction that splits one shadow fiber. Injective and empty
lenses exercise the boundary cases without asserting certificate inhabitation.
-/

namespace SixBirdsSAU.Domain.LensDistinctionCases

open Framework Framework.LensDistinctions Cases.Imaginary

def blindFull : TheoryPackage := fullPackage blindLens (fun _ => ()) (fun _ => True)

def truthOnly : (Bool → Prop) → Prop := fun distinction => distinction = (fun _ => True)

theorem truth_only_sound (distinction : Bool → Prop) (declared : truthOnly distinction) :
    FullContent blindLens distinction := by
  change distinction = (fun _ => True) at declared
  subst distinction
  exact (full_content_iff_representable _ _).mpr ⟨fun _ => True, fun _ => Iff.rfl⟩

def blindWeak : TheoryPackage :=
  weakerPackage blindLens truthOnly truth_only_sound (fun _ => ()) (fun _ => True)

theorem weak_family_is_strict :
    blindWeak.expressiveContent (fun _ => True) ∧
    blindFull.expressiveContent (fun _ => False) ∧
    ¬ blindWeak.expressiveContent (fun _ => False) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact (full_content_iff_representable _ _).mpr ⟨fun _ => False, fun _ => Iff.rfl⟩
  · intro declared
    have equal := congrArg (fun p : Bool → Prop => p true) declared
    change False = True at equal
    exact equal.symm ▸ True.intro

def injectivePackage : TheoryPackage := fullPackage (id : Bool → Bool) id (fun _ => True)

theorem injective_distinction_inhabited : injectivePackage.expressiveContent booleanDistinction :=
  injective_lens_full id Function.injective_id _

def emptyPackage : TheoryPackage := fullPackage (id : Empty → Empty) id (fun _ => False)

theorem empty_lens_has_no_material :
    (∀ distinction : Empty → Prop, emptyPackage.expressiveContent distinction) ∧
    ¬ Nonempty emptyPackage.Carrier :=
  ⟨empty_carrier_full id, not_nonempty_empty⟩

def imaginaryPackage : TheoryPackage := fullPackage realShadow halfTurn (fun _ => True)

def positiveShadow (x : C4) : Prop := realShadow x = Y3.pos

theorem positive_shadow_declared : imaginaryPackage.expressiveContent positiveShadow :=
  (full_content_iff_representable _ _).mpr ⟨fun y => y = Y3.pos, fun _ => Iff.rfl⟩

def negativeQuarterShadow (x : C4) : Prop := realShadow (quarterTurn x) = Y3.neg

theorem quarter_shadow_not_declared : ¬ imaginaryPackage.expressiveContent negativeQuarterShadow := by
  apply split_distinction_excluded imaginaryPackage negativeQuarterShadow C4.i C4.negI rfl rfl
  intro wrong
  cases wrong

theorem genuine_shadow_fiber_control :
    realShadow C4.i = realShadow C4.negI ∧
    negativeQuarterShadow C4.i ∧ ¬ negativeQuarterShadow C4.negI ∧
    ¬ imaginaryPackage.expressiveContent negativeQuarterShadow :=
  ⟨rfl, rfl, (by intro wrong; cases wrong), quarter_shadow_not_declared⟩

end SixBirdsSAU.Domain.LensDistinctionCases
