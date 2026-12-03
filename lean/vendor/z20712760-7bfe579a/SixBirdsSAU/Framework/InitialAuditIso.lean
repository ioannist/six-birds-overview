import SixBirdsSAU.Framework.NativeLowerProfile
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
Initiality gives a unique actual isomorphism in the same lawful category.
Source realization compatibility is stated on the original typed data and on
every actual arrow, rather than supplied as a desired isomorphism conclusion.
No existence of initial objects or category recognition follows from size.
-/
noncomputable section
namespace SixBirdsSAU.Framework.InitialAuditIso
open CategoryTheory CategoryTheory.Limits
universe u v w r l
variable {C : Type u} [Category.{v} C]

def initialIso {X Y : C} (left : IsInitial X) (right : IsInitial Y) : X ≅ Y where
  hom := left.to Y
  inv := right.to X
  hom_inv_id := left.hom_ext _ _
  inv_hom_id := right.hom_ext _ _

theorem initial_iso_unique (X Y : C) (left : IsInitial X) (right : IsInitial Y) :
    ∃! e : X ≅ Y, e.hom = left.to Y ∧ e.inv = right.to X := by
  refine ⟨initialIso left right, ⟨rfl, rfl⟩, ?_⟩
  intro other _
  apply Iso.ext
  exact left.hom_ext _ _

inductive LowerMode where
  | embedded
  | quotient

def LowerAction (mode : LowerMode) (Lower : Type l) (Upper : Type w) : Type (max l w) :=
  match mode with
  | .embedded => Lower → Upper
  | .quotient => Upper → Lower

/-- The fixed complete native lower theory, I0 and posed problem do not change
across objects. Its carrier and answer family come from those exact values.
The role witness types and their audit tests are original declared data; this
does not assert that any role is active or that an exact-six upgrade exists. -/
structure Data (mode : LowerMode) (F : NativeLowerProfile.Profile)
    (C : Type u) [Category.{v} C] where
  Carrier : C → Type w
  lower : ∀ X, LowerAction mode F.theory.Carrier (Carrier X)
  hidden : ∀ X, Set (Carrier X)
  internalExpression : ∀ X, Option (Carrier X)
  answer : C → F.data.Answer F.problem
  blocked : ∀ X, Set (Carrier X)
  RoleWitness : C → PrimitiveRole → Type r
  roleAudit : ∀ X role, RoleWitness X role → Prop
  roleEquivalence : ∀ role, Setoid (Σ X, RoleWitness X role)
  roleAudit_congr : ∀ role {X Y} (source : RoleWitness X role) (target : RoleWitness Y role),
    (roleEquivalence role).r ⟨X, source⟩ ⟨Y, target⟩ →
      (roleAudit X role source ↔ roleAudit Y role target)
  map : ∀ {X Y}, (X ⟶ Y) → Carrier X → Carrier Y
  map_id : ∀ X x, map (𝟙 X) x = x
  map_comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) x, map (f ≫ g) x = map g (map f x)
  roleMap : ∀ {X Y}, (X ⟶ Y) → ∀ role, RoleWitness X role → RoleWitness Y role

variable {F : NativeLowerProfile.Profile}
variable {mode : LowerMode} (D : Data mode F C)

/-- The lower presentation is fixed by the declaration. Embedded and quotient
presentations use their own actual maps; neither needs an unused inverse map. -/
def LowerPreserved {X Y : C} (f : X ⟶ Y) : Prop := by
  cases mode
  · exact ∀ lower, D.map f (D.lower X lower) = D.lower Y lower
  · exact ∀ x, D.lower Y (D.map f x) = D.lower X x

/-- The source permits internal expression transport or equality of the
descended answers. Neither alternative is an arbitrary proposition field. -/
def ExpressionPreserved {X Y : C} (f : X ⟶ Y) : Prop :=
  (∃ x y, D.internalExpression X = some x ∧ D.internalExpression Y = some y ∧ D.map f x = y) ∨
    D.answer X = D.answer Y

structure Preserves {X Y : C} (f : X ⟶ Y) : Prop where
  lower : LowerPreserved D f
  hidden : ∀ x, x ∈ D.hidden X → D.map f x ∈ D.hidden Y
  expression : ExpressionPreserved D f
  nonclaims : ∀ x, x ∈ D.blocked X → D.map f x ∈ D.blocked Y
  roles : ∀ role witness,
    (D.roleEquivalence role).r ⟨X, witness⟩ ⟨Y, D.roleMap f role witness⟩

theorem role_audit_iff {X Y : C} (f : X ⟶ Y) (preserved : Preserves D f)
    (role : PrimitiveRole) (witness : D.RoleWitness X role) :
    D.roleAudit X role witness ↔ D.roleAudit Y role (D.roleMap f role witness) := by
  exact D.roleAudit_congr role witness (D.roleMap f role witness) (preserved.roles role witness)

theorem role_roundtrip_equivalent {X Y : C} (e : X ≅ Y)
    (forward : Preserves D e.hom) (backward : Preserves D e.inv)
    (role : PrimitiveRole) (witness : D.RoleWitness X role) :
    (D.roleEquivalence role).r ⟨X, witness⟩
      ⟨X, D.roleMap e.inv role (D.roleMap e.hom role witness)⟩ := by
  exact (D.roleEquivalence role).trans (forward.roles role witness)
    (backward.roles role (D.roleMap e.hom role witness))

theorem mapped_inverse {X Y : C} (e : X ≅ Y) :
    Function.LeftInverse (D.map e.inv) (D.map e.hom) ∧
      Function.RightInverse (D.map e.inv) (D.map e.hom) := by
  constructor
  · intro x
    rw [← D.map_comp, e.hom_inv_id, D.map_id]
  · intro y
    rw [← D.map_comp, e.inv_hom_id, D.map_id]

theorem mapped_bijective {X Y : C} (e : X ≅ Y) : Function.Bijective (D.map e.hom) := by
  have inverse := mapped_inverse D e
  refine ⟨inverse.1.injective, ?_⟩
  intro y
  exact ⟨D.map e.inv y, inverse.2 y⟩

theorem hidden_iff {X Y : C} (e : X ≅ Y)
    (forward : Preserves D e.hom) (backward : Preserves D e.inv) (x : D.Carrier X) :
    x ∈ D.hidden X ↔ D.map e.hom x ∈ D.hidden Y := by
  constructor
  · exact forward.hidden x
  · intro member
    have returned := backward.hidden (D.map e.hom x) member
    rwa [(mapped_inverse D e).1 x] at returned

theorem nonclaims_iff {X Y : C} (e : X ≅ Y)
    (forward : Preserves D e.hom) (backward : Preserves D e.inv) (x : D.Carrier X) :
    x ∈ D.blocked X ↔ D.map e.hom x ∈ D.blocked Y := by
  constructor
  · exact forward.nonclaims x
  · intro member
    have returned := backward.nonclaims (D.map e.hom x) member
    rwa [(mapped_inverse D e).1 x] at returned

/-- Source lemma lem:sau-initiality-unique-iso. The preservation premise is
the source's defining law for all realization arrows, and initiality is kept
explicit. No category, initial object, role activation or acceptance is inferred. -/
theorem initiality_unique_iso (arrows : ∀ {X Y : C} (f : X ⟶ Y), Preserves D f)
    (X Y : C) (left : IsInitial X) (right : IsInitial Y) :
    ∃! e : X ≅ Y, Preserves D e.hom ∧ Preserves D e.inv ∧
      Function.Bijective (D.map e.hom) ∧
      (∀ x, x ∈ D.hidden X ↔ D.map e.hom x ∈ D.hidden Y) ∧
      (∀ x, x ∈ D.blocked X ↔ D.map e.hom x ∈ D.blocked Y) ∧
      (∀ role witness, (D.roleEquivalence role).r ⟨X, witness⟩
        ⟨X, D.roleMap e.inv role (D.roleMap e.hom role witness)⟩) := by
  let e := initialIso left right
  have forward := arrows e.hom
  have backward := arrows e.inv
  refine ⟨e, ⟨forward, backward, mapped_bijective D e,
    hidden_iff D e forward backward, nonclaims_iff D e forward backward,
    role_roundtrip_equivalent D e forward backward⟩, ?_⟩
  intro other _
  apply Iso.ext
  exact left.hom_ext _ _

end SixBirdsSAU.Framework.InitialAuditIso
end
