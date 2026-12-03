import SixBirdsSAU.Framework.RepresentationCertificate
import Mathlib.Data.Set.Function

/-!
The source no-strictness proof factors through the image of the old interface.
This has no nonemptiness assumption. Extending the factor to the entire old
carrier requires exactly that a nonempty old carrier have a nonempty output.
The split defect, maps and their carriers are fixed throughout.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ImageFactorization
universe u v w
variable {S : Type u} {Old : Type v} {New : Type w}

def defect (old : S → Old) (promoted : S → New) : Set (S × S) :=
  {pair | old pair.1 = old pair.2 ∧ promoted pair.1 ≠ promoted pair.2}

def imageRead (old : S → Old) (s : S) : Set.range old := ⟨old s, ⟨s, rfl⟩⟩

def CommutesOnImage (old : S → Old) (promoted : S → New)
    (factor : Set.range old → New) : Prop :=
  ∀ s, promoted s = factor (imageRead old s)

theorem empty_iff_fiber_constant (old : S → Old) (promoted : S → New) :
    defect old promoted = ∅ ↔ ∀ s t, old s = old t → promoted s = promoted t := by
  classical
  constructor
  · intro empty s t same
    by_contra different
    have member : (s, t) ∈ defect old promoted := ⟨same, different⟩
    rw [empty] at member
    exact member
  · intro compatible
    apply Set.eq_empty_of_forall_notMem
    intro pair failed
    exact failed.2 (compatible pair.1 pair.2 failed.1)

theorem strict_iff_defect_nonempty (old : S → Old) (promoted : S → New) :
    Strict old promoted ↔ (defect old promoted).Nonempty := by
  constructor
  · rintro ⟨s, t, same, different⟩
    exact ⟨(s, t), same, different⟩
  · rintro ⟨pair, same, different⟩
    exact ⟨pair.1, pair.2, same, different⟩

theorem image_factor_unique (old : S → Old) (promoted : S → New)
    (factor₁ factor₂ : Set.range old → New)
    (law₁ : CommutesOnImage old promoted factor₁)
    (law₂ : CommutesOnImage old promoted factor₂) : factor₁ = factor₂ := by
  funext value
  obtain ⟨s, same⟩ := value.property
  have represented : imageRead old s = value := Subtype.ext same
  rw [← represented]
  exact (law₁ s).symm.trans (law₂ s)

/-- Source proposition prop:sau-no-strictness, with uniqueness of the image
factor and independent universes. No output default is supplied or assumed. -/
theorem no_strictness (old : S → Old) (promoted : S → New)
    (empty : defect old promoted = ∅) :
    (∃! factor : Set.range old → New, CommutesOnImage old promoted factor) ∧
      ¬ Strict old promoted := by
  have compatible := (empty_iff_fiber_constant old promoted).mp empty
  let factor : Set.range old → New := fun value => promoted (Classical.choose value.property)
  have law : CommutesOnImage old promoted factor := by
    intro s
    exact compatible s (Classical.choose (imageRead old s).property)
      (Classical.choose_spec (imageRead old s).property).symm
  refine ⟨⟨factor, law, ?_⟩, ?_⟩
  · intro other otherLaw
    exact image_factor_unique old promoted other factor otherLaw law
  · rintro ⟨s, t, same, different⟩
    exact different (compatible s t same)

theorem image_factor_iff_empty (old : S → Old) (promoted : S → New) :
    (∃ factor, CommutesOnImage old promoted factor) ↔ defect old promoted = ∅ := by
  constructor
  · rintro ⟨factor, law⟩
    apply (empty_iff_fiber_constant old promoted).mpr
    intro s t same
    have readSame : imageRead old s = imageRead old t := Subtype.ext same
    rw [law s, readSame, ← law t]
  · intro empty
    obtain ⟨factor, law, _⟩ := (no_strictness old promoted empty).1
    exact ⟨factor, law⟩

/-- The exact total-factor boundary includes empty carriers. In particular,
empty split defects alone do not imply a total factor with empty output. -/
theorem total_factor_iff (old : S → Old) (promoted : S → New) :
    (∃ factor : Old → New, ∀ s, promoted s = factor (old s)) ↔
      defect old promoted = ∅ ∧ (Nonempty Old → Nonempty New) := by
  classical
  constructor
  · rintro ⟨factor, law⟩
    refine ⟨(empty_iff_fiber_constant old promoted).mpr ?_, ?_⟩
    · intro s t same
      rw [law s, same, ← law t]
    · rintro ⟨value⟩
      exact ⟨factor value⟩
  · rintro ⟨empty, inhabited⟩
    obtain ⟨imageFactor, law, _⟩ := (no_strictness old promoted empty).1
    let factor : Old → New := fun value =>
      if member : value ∈ Set.range old then imageFactor ⟨value, member⟩
      else Classical.choice (inhabited ⟨value⟩)
    refine ⟨factor, ?_⟩
    intro s
    change promoted s = if member : old s ∈ Set.range old then
      imageFactor ⟨old s, member⟩ else Classical.choice (inhabited ⟨old s⟩)
    rw [dif_pos (Set.mem_range_self s)]
    exact law s

theorem total_factor_of_surjective (old : S → Old) (promoted : S → New)
    (onto : Function.Surjective old) (empty : defect old promoted = ∅) :
    ∃ factor : Old → New, ∀ s, promoted s = factor (old s) := by
  apply (total_factor_iff old promoted).mpr
  refine ⟨empty, ?_⟩
  rintro ⟨value⟩
  obtain ⟨s, _⟩ := onto value
  exact ⟨promoted s⟩

theorem representation_no_strictness {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (empty : defect B.oldView B.newView = ∅) :
    (∃! factor, CommutesOnImage B.oldView B.newView factor) ∧
      ∀ U answer, ¬ RepresentationSAU B U answer := by
  have factored := no_strictness B.oldView B.newView empty
  refine ⟨factored.1, ?_⟩
  rintro U answer ⟨certificate⟩
  exact factored.2 certificate.strictness

end SixBirdsSAU.Framework.ImageFactorization
end
