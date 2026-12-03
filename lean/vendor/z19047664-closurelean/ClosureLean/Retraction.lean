universe u v

namespace ClosureLean

class SmallCat (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : {X : Obj} → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  assoc :
    ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
      comp (comp f g) h = comp f (comp g h)
  id_left :
    ∀ {X Y : Obj} (f : Hom X Y), comp id f = f
  id_right :
    ∀ {X Y : Obj} (f : Hom X Y), comp f id = f

notation:10 X " ⟶ " Y => SmallCat.Hom X Y
notation "𝟙" => SmallCat.id
infixr:80 " ≫ " => SmallCat.comp

theorem idempotent_of_retraction_typed
    {Obj : Type u} [SmallCat Obj]
    {Z X : Obj}
    (Q : Z ⟶ X)
    (U : X ⟶ Z)
    (h : U ≫ Q = 𝟙) :
    (Q ≫ U) ≫ (Q ≫ U) = Q ≫ U := by
  have h_assoc_inner : U ≫ (Q ≫ U) = (U ≫ Q) ≫ U := by
    simpa using (SmallCat.assoc U Q U).symm
  calc
    (Q ≫ U) ≫ (Q ≫ U) = Q ≫ (U ≫ (Q ≫ U)) := by
      simpa using (SmallCat.assoc Q U (Q ≫ U))
    _ = Q ≫ ((U ≫ Q) ≫ U) := by
      rw [h_assoc_inner]
    _ = Q ≫ (𝟙 ≫ U) := by
      rw [h]
    _ = Q ≫ U := by
      rw [SmallCat.id_left]

end ClosureLean
