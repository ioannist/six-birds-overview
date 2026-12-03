import Mathlib.Data.Set.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
The literal universal factorization condition for a declared audit family on
an actual quotient. Admission is a primitive description of the allowed maps;
it does not assert compatibility or a factorization. Vanishing on the declared
null set and compatibility with all quotient classes are separate conditions.
-/

namespace SixBirdsSAU.Framework.QuotientLedger

structure AuditFamily (M : Type u) where
  Index : Type v
  Target : Index → Type w
  nullValue : (i : Index) → Target i
  admits : (i : Index) → (M → Target i) → Prop

def KillsNull {M : Type u} (N : Set M) {A : Type v} (nullValue : A)
    (audit : M → A) : Prop :=
  ∀ x ∈ N, audit x = nullValue

def Compatible {M : Type u} (r : Setoid M) {A : Type v} (audit : M → A) : Prop :=
  ∀ x y, r.r x y → audit x = audit y

def FactorsUniquely {M : Type u} (r : Setoid M) {A : Type v}
    (audit : M → A) : Prop :=
  ∃! descended : Quotient r → A, ∀ x, descended (Quotient.mk r x) = audit x

/-- This predicate may fail for a declared family. The quotient is actual;
neither its universal property nor an audit's compatibility is stored data. -/
def Minimal {M : Type u} (r : Setoid M) (N : Set M) (F : AuditFamily M) : Prop :=
  ∀ i audit, F.admits i audit →
    KillsNull N (F.nullValue i) audit → FactorsUniquely r audit

/-- The declared null data are exactly the actual null class, rather than an
unrelated set supplied beside an arbitrary quotient. -/
structure Presentation (M : Type u) (N : Set M) where
  relation : Setoid M
  base : M
  nullClass : ∀ x, relation.r x base ↔ x ∈ N

def PresentedMinimal {M : Type u} {N : Set M} (D : Presentation M N)
    (F : AuditFamily M) : Prop := Minimal D.relation N F

theorem presentation_null_exact {M : Type u} {N : Set M} (D : Presentation M N)
    (x : M) : Quotient.mk D.relation x = Quotient.mk D.relation D.base ↔ x ∈ N := by
  constructor
  · intro same
    exact (D.nullClass x).mp (Quotient.exact same)
  · intro member
    exact Quotient.sound ((D.nullClass x).mpr member)

/-- Source algebraic packages supply their actual group operations and declared
subgroup. The quotient relation is constructed, never an arbitrary input. -/
inductive CosetPresentation (M : Type u) (N : Set M) where
  | additive (algebra : AddGroup M) (subobject : @AddSubgroup M algebra)
      (membership : ∀ x, x ∈ subobject ↔ x ∈ N)
  | multiplicative (algebra : Group M) (subobject : @Subgroup M algebra)
      (membership : ∀ x, x ∈ subobject ↔ x ∈ N)

def CosetPresentation.toPresentation {M : Type u} {N : Set M}
    (D : CosetPresentation M N) : Presentation M N :=
  match D with
  | .additive algebra subobject membership =>
    letI := algebra
    { relation := QuotientAddGroup.leftRel subobject
      base := 0
      nullClass := fun x => by
        have nullLaw : (QuotientAddGroup.leftRel subobject).r x 0 ↔ x ∈ subobject := by
          simp [QuotientAddGroup.leftRel_apply]
        exact nullLaw.trans (membership x) }
  | .multiplicative algebra subobject membership =>
    letI := algebra
    { relation := QuotientGroup.leftRel subobject
      base := 1
      nullClass := fun x => by
        have nullLaw : (QuotientGroup.leftRel subobject).r x 1 ↔ x ∈ subobject := by
          simp [QuotientGroup.leftRel_apply]
        exact nullLaw.trans (membership x) }

/-- Universal factorization on the cosets of the same actual source subobject. -/
def CanonicalMinimal {M : Type u} {N : Set M} (D : CosetPresentation M N)
    (F : AuditFamily M) : Prop := PresentedMinimal D.toPresentation F

theorem factors_uniquely_iff_compatible {M : Type u} (r : Setoid M)
    {A : Type v} (audit : M → A) :
    FactorsUniquely r audit ↔ Compatible r audit := by
  constructor
  · rintro ⟨descended, commutes, _⟩ x y related
    rw [← commutes x, ← commutes y, Quotient.sound related]
  · intro compatible
    refine ⟨Quotient.lift audit (fun x y related => compatible x y related),
      fun _ => rfl, ?_⟩
    intro other commutes
    funext q
    exact Quotient.inductionOn q (fun x => commutes x)

theorem minimal_iff_compatible {M : Type u} (r : Setoid M) (N : Set M)
    (F : AuditFamily M) :
    Minimal r N F ↔ ∀ i audit, F.admits i audit →
      KillsNull N (F.nullValue i) audit → Compatible r audit := by
  unfold Minimal
  simp only [factors_uniquely_iff_compatible]

def booleanFamily (M : Type u) : AuditFamily M where
  Index := Unit
  Target := fun _ => Bool
  nullValue := fun _ => false
  admits := fun _ _ => True

/-- An audit supported at a single non-null point vanishes on every null datum. -/
noncomputable def pointAudit {M : Type u} (point : M) : M → Bool := by
  classical
  exact fun x => if x = point then true else false

theorem point_audit_kills_null {M : Type u} (N : Set M) (point : M)
    (outside : point ∉ N) : KillsNull N false (pointAudit point) := by
  classical
  intro x member
  have different : x ≠ point := fun same => outside (same ▸ member)
  simp [pointAudit, different]

theorem point_audit_separates {M : Type u} (x y : M) (different : x ≠ y) :
    pointAudit x x ≠ pointAudit x y := by
  classical
  simp [pointAudit, Ne.symm different]

/-- Arbitrary null-preserving functions can identify distinct points only
inside the null set. Boolean targets already detect every forbidden collapse. -/
theorem boolean_minimal_iff {M : Type u} (r : Setoid M) (N : Set M) :
    Minimal r N (booleanFamily M) ↔
      ∀ x y, r.r x y → x = y ∨ (x ∈ N ∧ y ∈ N) := by
  rw [minimal_iff_compatible]
  constructor
  · intro universal x y related
    classical
    by_cases same : x = y
    · exact Or.inl same
    · right
      constructor
      · by_contra outside
        exact point_audit_separates x y same
          (universal () (pointAudit x) trivial (point_audit_kills_null N x outside)
            x y related)
      · by_contra outside
        exact point_audit_separates y x (Ne.symm same)
          (universal () (pointAudit y) trivial (point_audit_kills_null N y outside)
            y x (r.symm related))
  · intro legal i audit _ kills x y related
    rcases legal x y related with rfl | ⟨hx, hy⟩
    · rfl
    · exact (kills x hx).trans (kills y hy).symm

/-- The Boolean criterion suffices for every target and every declared family.
Algebraic audit families can factor under weaker conditions. -/
theorem all_families_of_boolean_minimal {M : Type u} (r : Setoid M) (N : Set M)
    (h : Minimal r N (booleanFamily M)) (F : AuditFamily M) : Minimal r N F := by
  apply (minimal_iff_compatible r N F).mpr
  intro i audit _ kills x y related
  rcases (boolean_minimal_iff r N).mp h x y related with rfl | ⟨hx, hy⟩
  · rfl
  · exact (kills x hx).trans (kills y hy).symm

end SixBirdsSAU.Framework.QuotientLedger
