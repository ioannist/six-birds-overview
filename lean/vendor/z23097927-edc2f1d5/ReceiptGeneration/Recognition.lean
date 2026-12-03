import ReceiptGeneration.Doctrine

namespace ReceiptGeneration
universe u v w

structure RecognitionLanguage (U : Type u) where
  Test : Type v
  Result : Test → Type w
  eval : (t : Test) → U → Result t

def RecognitionLanguage.Equiv {U : Type u} (R : RecognitionLanguage U) (x y : U) : Prop :=
  ∀ t, R.eval t x = R.eval t y

def RecognitionLanguage.setoid {U : Type u} (R : RecognitionLanguage U) : Setoid U where
  r := R.Equiv
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h k t => (h t).trans (k t)⟩

theorem RG_T2_equiv {U : Type u} (R : RecognitionLanguage U) :
    Equivalence R.Equiv := R.setoid.iseqv

def RecognitionLanguage.Class {U : Type u} (R : RecognitionLanguage U) := Quotient R.setoid

def RecognitionLanguage.classOf {U : Type u} (R : RecognitionLanguage U) (x : U) : R.Class :=
  Quotient.mk R.setoid x

theorem class_eq_iff {U : Type u} (R : RecognitionLanguage U) (x y : U) :
    R.classOf x = R.classOf y ↔ R.Equiv x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem empty_language_total {U : Type u} (R : RecognitionLanguage U)
    (h : R.Test → False) (x y : U) : R.Equiv x y := fun t => False.elim (h t)

/-- Exhaustive semantic signatures are a faithful language, not a role classifier. -/
def identityLanguage (U : Type u) : RecognitionLanguage U where
  Test := Unit
  Result := fun _ => U
  eval := fun _ x => x

theorem identity_recognition {U : Type u} (x y : U) :
    (identityLanguage U).Equiv x y ↔ x = y :=
  ⟨fun h => h (), fun h _ => h⟩

end ReceiptGeneration
