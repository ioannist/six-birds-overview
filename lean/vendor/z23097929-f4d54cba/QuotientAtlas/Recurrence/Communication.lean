import QuotientAtlas.Recurrence.Graph

/-!
# QuotientAtlas.Recurrence.Communication

Mutual reachability is an equivalence relation.  Its equivalence classes are
the communicating classes of the support graph.
-/

namespace QuotientAtlas.Recurrence

universe u

/-- Mutual reachability. -/
def Communicates {X : Type u} (Step : X → X → Prop) (x y : X) : Prop :=
  Reachable Step x y ∧ Reachable Step y x

@[refl] theorem communicates_refl {X : Type u} (Step : X → X → Prop) (x : X) :
    Communicates Step x x := by
  exact ⟨Reachable.refl x, Reachable.refl x⟩

@[symm] theorem communicates_symm {X : Type u} {Step : X → X → Prop}
    {x y : X} : Communicates Step x y → Communicates Step y x := by
  rintro ⟨hxy, hyx⟩
  exact ⟨hyx, hxy⟩

theorem communicates_trans {X : Type u} {Step : X → X → Prop}
    {x y z : X} :
    Communicates Step x y → Communicates Step y z → Communicates Step x z := by
  rintro ⟨hxy, hyx⟩ ⟨hyz, hzy⟩
  exact ⟨reachable_trans hxy hyz, reachable_trans hzy hyx⟩

/-- Communication is an equivalence relation on the whole state carrier. -/
theorem communicates_equivalence {X : Type u} (Step : X → X → Prop) :
    Equivalence (Communicates Step) :=
  ⟨communicates_refl Step, communicates_symm, communicates_trans⟩

/-- Communication setoid. -/
def communicationSetoid {X : Type u} (Step : X → X → Prop) : Setoid X where
  r := Communicates Step
  iseqv := communicates_equivalence Step

/-- The communicating class of a representative. -/
def CommunicationClass {X : Type u} (Step : X → X → Prop) (x : X) : X → Prop :=
  fun y => Communicates Step x y

/-- Communicating representatives determine the same class. -/
theorem communicationClass_iff_of_communicates {X : Type u}
    {Step : X → X → Prop} {x y : X} (hxy : Communicates Step x y) (z : X) :
    CommunicationClass Step x z ↔ CommunicationClass Step y z := by
  constructor
  · intro hxz
    exact communicates_trans (communicates_symm hxy) hxz
  · intro hyz
    exact communicates_trans hxy hyz

/-- If two communicating classes overlap, they are extensionally equal. -/
theorem communication_classes_equal_of_overlap {X : Type u}
    {Step : X → X → Prop} {x y z : X}
    (hxz : CommunicationClass Step x z)
    (hyz : CommunicationClass Step y z) :
    ∀ w : X, CommunicationClass Step x w ↔ CommunicationClass Step y w := by
  have hxy : Communicates Step x y :=
    communicates_trans hxz (communicates_symm hyz)
  intro w
  exact communicationClass_iff_of_communicates hxy w

end QuotientAtlas.Recurrence
