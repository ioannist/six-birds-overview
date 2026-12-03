import SixBirdsSAU.Framework.QuotientLedger
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Prod

/-!
The invariant profile is a pointwise membership pattern on the actual selected
object and expression. Its lower set is identified with the entire fixed set.
This identification is a source premise, not a conclusion supplied for the
selected expression. Input-orbit independence is a separate, stronger property.
-/

namespace SixBirdsSAU.Framework.InvariantProfile

variable {G : Type u} [Group G] {L : Type v} [MulAction G L]

structure FixedLayer (G : Type u) [Group G] (L : Type v) [MulAction G L] where
  lower : Set L
  exactFixed : ∀ x, x ∈ lower ↔ ∀ g : G, g • x = x

def canonicalLayer (G : Type u) [Group G] (L : Type v) [MulAction G L] : FixedLayer G L where
  lower := {x | ∀ g : G, g • x = x}
  exactFixed := fun _ => Iff.rfl

theorem lower_determined (D E : FixedLayer G L) : D.lower = E.lower := by
  exact Set.ext (fun x => (D.exactFixed x).trans (E.exactFixed x).symm)

def At (D : FixedLayer G L) (u : L) (expression : L → L) : Prop :=
  u ∉ D.lower ∧ ∀ g : G, g • expression u = expression u

def HasProfile (D : FixedLayer G L) (expression : L → L) : Prop :=
  ∃ u, At D u expression

/-- Typed extension for a composite with a different output carrier. -/
def Between {A : Type w} [MulAction G A] (D : FixedLayer G L)
    (E : FixedLayer G A) (u : L) (expression : L → A) : Prop :=
  u ∉ D.lower ∧ expression u ∈ E.lower

theorem at_iff_membership (D : FixedLayer G L) (u : L) (expression : L → L) :
    At D u expression ↔ u ∉ D.lower ∧ expression u ∈ D.lower := by
  exact and_congr Iff.rfl (D.exactFixed (expression u)).symm

theorem has_profile_iff_membership (D : FixedLayer G L) (expression : L → L) :
    HasProfile D expression ↔ ∃ u, u ∉ D.lower ∧ expression u ∈ D.lower := by
  exact exists_congr (fun u => at_iff_membership D u expression)

theorem between_iff_membership {A : Type w} [MulAction G A]
    (D : FixedLayer G L) (E : FixedLayer G A) (u : L) (expression : L → A) :
    Between D E u expression ↔ u ∉ D.lower ∧ expression u ∈ E.lower := by
  rfl

theorem lower_return_unique {A : Type w} [MulAction G A]
    {D : FixedLayer G L} {E : FixedLayer G A} {u : L} {expression : L → A}
    (h : Between D E u expression) :
    ∃! a : E.lower, (a : A) = expression u := by
  refine ⟨⟨expression u, h.2⟩, rfl, ?_⟩
  intro other matchesValue
  exact Subtype.ext matchesValue

theorem at_lower_return_unique {D : FixedLayer G L} {u : L} {expression : L → L}
    (h : At D u expression) : ∃! a : D.lower, (a : L) = expression u :=
  lower_return_unique ((at_iff_membership D u expression).mp h)

theorem nonbase_has_moving_symmetry (D : FixedLayer G L) (u : L)
    (outside : u ∉ D.lower) : ∃ g : G, g • u ≠ u := by
  classical
  by_contra noMoving
  apply outside
  exact (D.exactFixed u).mpr (fun g => by
    by_contra moved
    exact noMoving ⟨g, moved⟩)

theorem identity_profile_impossible (D : FixedLayer G L) (u : L) : ¬ At D u id :=
  fun h => h.1 ((D.exactFixed u).mpr h.2)

theorem base_object_blocks (D : FixedLayer G L) (u : L) (expression : L → L)
    (base : u ∈ D.lower) : ¬ At D u expression := fun h => h.1 base

/-- The raw profile admits an expression whose output is already lower. It
therefore does not by itself establish saturation or strict usefulness. -/
theorem already_lower_output_profile (D : FixedLayer G L) (u b : L)
    (outside : u ∉ D.lower) (base : b ∈ D.lower) : At D u (fun _ => b) :=
  ⟨outside, (D.exactFixed b).mp base⟩

def tupleLayer (D : FixedLayer G L) (ι : Type w) : FixedLayer G (ι → L) where
  lower := {f | ∀ i, f i ∈ D.lower}
  exactFixed := fun f => by
    constructor
    · intro member g
      funext i
      exact (D.exactFixed (f i)).mp (member i) g
    · intro fixed i
      exact (D.exactFixed (f i)).mpr (fun g => congrFun (fixed g) i)

def productLayer {A : Type w} [MulAction G A] (D : FixedLayer G L)
    (E : FixedLayer G A) : FixedLayer G (L × A) where
  lower := {pair | pair.1 ∈ D.lower ∧ pair.2 ∈ E.lower}
  exactFixed := fun pair => by
    constructor
    · intro member g
      exact Prod.ext ((D.exactFixed _).mp member.1 g) ((E.exactFixed _).mp member.2 g)
    · intro fixed
      exact ⟨(D.exactFixed _).mpr (fun g => congrArg Prod.fst (fixed g)),
        (E.exactFixed _).mpr (fun g => congrArg Prod.snd (fixed g))⟩

def OrbitInsensitive {A : Type w} (expression : L → A) : Prop :=
  ∀ g : G, ∀ x, expression (g • x) = expression x

theorem orbit_factorization_iff {A : Type w} (expression : L → A) :
    QuotientLedger.FactorsUniquely (MulAction.orbitRel G L) expression ↔
      OrbitInsensitive (G := G) expression := by
  rw [QuotientLedger.factors_uniquely_iff_compatible]
  constructor
  · intro compatible g x
    exact compatible (g • x) x
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  · intro insensitive x y related
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp related)
    exact insensitive g y

/-- Uniform fixed outputs and input-orbit independence construct a whole
lower-valued return on the actual orbit quotient. Pointwise At alone cannot. -/
theorem uniform_lower_orbit_return {A : Type w} [MulAction G A]
    (E : FixedLayer G A) (expression : L → A)
    (fixed : ∀ x, ∀ g : G, g • expression x = expression x)
    (insensitive : OrbitInsensitive (G := G) expression) :
    ∃! descended : Quotient (MulAction.orbitRel G L) → E.lower,
      ∀ x, (descended (Quotient.mk _ x) : A) = expression x := by
  let output : L → E.lower := fun x => ⟨expression x, (E.exactFixed _).mpr (fixed x)⟩
  have compatible : OrbitInsensitive (G := G) output := by
    intro g x
    exact Subtype.ext (insensitive g x)
  obtain ⟨descended, commutes, unique⟩ := (orbit_factorization_iff output).mpr compatible
  refine ⟨descended, fun x => congrArg Subtype.val (commutes x), ?_⟩
  intro other valueEquation
  apply unique other
  intro x
  exact Subtype.ext (valueEquation x)

end SixBirdsSAU.Framework.InvariantProfile
