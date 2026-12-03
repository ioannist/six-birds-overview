import B2.Adequacy
import B2.Logic.Polarity

/-! B2-T9. The two systems have equal public behavior at EVERY finite horizon,
but are not conjugate even if a purported conjugacy may change public labels.
This is the direct B2 construction proposed in the supplied scan §29B/D;
P5's diagnostic boundaries are a precedent, not this theorem's proof. -/
namespace B2.NonIdentifiability
open Adequacy

abbrev State := Bool × Bool

def f0 (s : State) : State := (!s.1, s.2)
def f1 (s : State) : State := (!s.1, false)
def signature : Signature := ⟨1,1,fun _ => 2⟩
def value (b : Bool) : Fin 2 := if b then 1 else 0

def publicSystem : System signature Bool where
  step := fun _ x => some (!x)
  read := fun _ x => value x

def keep : System signature State where
  step := fun _ x => some (f0 x)
  read := fun _ x => value x.1

def erase : System signature State where
  step := fun _ x => some (f1 x)
  read := fun _ x => value x.1

def keepPublic : Hom keep publicSystem where
  map := Prod.fst
  step := by intros; rfl
  read := by intros; rfl

def erasePublic : Hom erase publicSystem where
  map := Prod.fst
  step := by intros; rfl
  read := by intros; rfl

theorem B2_T9_words (w : List signature.Command) (s t : State) (h : s.1 = t.1) :
    (run keep w s).map Prod.fst = (run erase w t).map Prod.fst := by
  calc
    _ = run publicSystem w s.1 := keepPublic.word w s
    _ = run publicSystem w t.1 := congrArg (run publicSystem w) h
    _ = _ := (erasePublic.word w t).symm

theorem B2_T9_language (s t : State) (h : s.1 = t.1) (p : Formula signature) :
    Sat keep s p ↔ Sat erase t p := by
  have he : Sat publicSystem s.1 p ↔ Sat publicSystem t.1 p := by rw [h]
  exact (keepPublic.sat s p).trans (he.trans (erasePublic.sat t p).symm)

theorem B2_T9_allState (p : Formula signature) : AllStateLaw keep p ↔ AllStateLaw erase p :=
  (keepPublic.allState (fun x => ⟨(x,false),rfl⟩) p).trans
    (erasePublic.allState (fun x => ⟨(x,false),rfl⟩) p).symm

def Injective {X Y : Type} (f : X → Y) : Prop := ∀ x y, f x = f y → x = y

theorem f0_involutive (x : State) : f0 (f0 x) = x := by
  rcases x with ⟨x,h⟩
  cases x <;> cases h <;> rfl

theorem f0_injective : Injective f0 := by
  intro x y h
  have hh := congrArg f0 h
  simpa only [f0_involutive] using hh

theorem f0_surjective : ∀ y, ∃ x, f0 x = y := fun y => ⟨f0 y,f0_involutive y⟩

theorem f1_not_injective : ¬ Injective f1 := by
  intro h
  have he := h (false,false) (false,true) (by rfl)
  have bad : false = true := congrArg Prod.snd he
  cases bad

/-- Full dynamical conjugacy; observation preservation is not required. -/
structure Conjugacy {X Y : Type} (f : X → X) (g : Y → Y) where
  forward : X → Y
  backward : Y → X
  left_inverse : ∀ x, backward (forward x) = x
  right_inverse : ∀ y, forward (backward y) = y
  commutes : ∀ x, forward (f x) = g (forward x)

theorem Conjugacy.forward_injective {X Y : Type} {f : X → X} {g : Y → Y}
    (e : Conjugacy f g) : Injective e.forward := by
  intro x y h
  have he := congrArg e.backward h
  simpa only [e.left_inverse] using he

theorem Conjugacy.preserves_injective {X Y : Type} {f : X → X} {g : Y → Y}
    (e : Conjugacy f g) (hf : Injective f) : Injective g := by
  intro y z h
  have he : e.forward (f (e.backward y)) = e.forward (f (e.backward z)) := by
    rw [e.commutes, e.commutes, e.right_inverse, e.right_inverse]
    exact h
  have hf' := hf (e.backward y) (e.backward z) (e.forward_injective _ _ he)
  have h' := congrArg e.forward hf'
  simpa only [e.right_inverse] using h'

theorem B2_T9_nonconjugate : ¬ Nonempty (Conjugacy f0 f1) := by
  rintro ⟨e⟩
  exact f1_not_injective (e.preserves_injective f0_injective)

/-- A constitutive equation is lost even though every public formula agrees. -/
theorem constitutive_equation_differs :
    (∀ x, f0 (f0 x) = x) ∧ ¬ (∀ x, f1 (f1 x) = x) := by
  refine ⟨f0_involutive, ?_⟩
  intro h
  have bad : (false,false) = (false,true) := h (false,true)
  have he : false = true := congrArg Prod.snd bad
  cases he

theorem distinct_dynamics :
    keep.step ⟨0, by decide⟩ (false,true) ≠ erase.step ⟨0, by decide⟩ (false,true) := by decide

/-- An explicit admitted two-model class; these are genuinely different full
systems, not two names for the same system. Both start with the same public bit. -/
def model (m : Bool) : System signature State := if m then erase else keep

def modelSat (m : Bool) (p : Formula signature) : Prop := Sat (model m) (false,true) p

theorem models_sameTruth (a b : Bool) (p : Formula signature) : modelSat a p ↔ modelSat b p := by
  have h := B2_T9_language (false,true) (false,true) rfl p
  cases a <;> cases b
  · rfl
  · exact h
  · exact h.symm
  · rfl

def selected (m : Bool) : Prop := m = false

theorem alternate_in_modelClosure : Logic.ModelClosure modelSat selected true := by
  intro p hp
  exact (models_sameTruth false true p).mp (hp false rfl)

theorem B2_T9_closure_strict :
    Logic.Included selected (Logic.ModelClosure modelSat selected) ∧
    Logic.ModelClosure modelSat selected true ∧ ¬ selected true :=
  ⟨Logic.model_extensive modelSat selected, alternate_in_modelClosure, by simp [selected]⟩

theorem modelClosure_all (m : Bool) : Logic.ModelClosure modelSat selected m := by
  intro p hp
  exact (models_sameTruth false m p).mp (hp false rfl)

/-- Separate closure boundary: selecting one model of an axiom set need not
recover exactly the semantic consequences common to all its admitted models. -/
def publicSat (b : Bool) (p : Formula signature) : Prop := Sat publicSystem b p

def readZero : Formula signature :=
  .readEq [] ⟨0, by decide⟩ ⟨0, by decide⟩

theorem selected_model_more_than_seed_closure :
    publicSat false readZero ∧
    ¬ Logic.StatementClosure publicSat (fun _ => False) readZero := by
  constructor
  · simp [publicSat, readZero, Sat, run, publicSystem, value]
  · intro h
    have hp := h true (fun _ hp => False.elim hp)
    simpa [publicSat, readZero, Sat, run, publicSystem, value] using hp

end B2.NonIdentifiability
