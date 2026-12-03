import P15.Core.Objects

namespace P15.Partial
abbrev Map (A B : Type) := A → Option B

def identity : Map A A := some

def comp (f : Map A B) (g : Map B C) : Map A C :=
  fun a => (f a).bind g

@[simp] theorem P15_T1_left_unit (f : Map A B) : comp identity f=f := by
  funext x; rfl
@[simp] theorem P15_T1_right_unit (f : Map A B) : comp f identity=f := by
  funext x; cases h:f x <;> simp [comp,identity,h]
theorem P15_T1_assoc (f : Map A B) (g : Map B C) (h : Map C D) :
    comp (comp f g) h=comp f (comp g h) := by
  funext x; cases hx:f x <;> simp [comp,hx]

def Admitted (f : Map A B) (a : A) : Prop := ∃ b,f a=some b

theorem P15_T1_composite_domain (f : Map A B) (g : Map B C) (a : A) :
    Admitted (comp f g) a ↔ ∃ b,f a=some b ∧ Admitted g b := by
  cases h:f a <;> simp [Admitted,comp,h]

/-- Refining an input scope is explicit; it does not justify a new total map. -/
def restrict (f : Map A B) (P : A → Prop) : Map {a // P a} B := fun a => f a.val

theorem P15_T1_restrict_comp (f : Map A B) (g : Map B C) (P : A → Prop) :
    restrict (comp f g) P=comp (restrict f P) g := rfl

end P15.Partial
