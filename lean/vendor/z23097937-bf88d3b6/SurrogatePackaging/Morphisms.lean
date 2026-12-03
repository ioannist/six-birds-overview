import SurrogatePackaging.Graded

/-! Actual maps and category laws, rather than a registry of checked flags. -/
namespace SurrogatePackaging

structure ToleranceMap {X Y : Type} (T : Tolerance X) (S : Tolerance Y) where
  toFun : X → Y
  preserves : ∀ {x y}, T.r x y → S.r (toFun x) (toFun y)

namespace ToleranceMap
variable {X Y Z W : Type} {T : Tolerance X} {S : Tolerance Y}
  {U : Tolerance Z} {V : Tolerance W}
@[ext] theorem ext {f g : ToleranceMap T S}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have he : f.toFun = g.toFun := funext h
  cases f
  cases g
  cases he
  rfl

def id (T : Tolerance X) : ToleranceMap T T := ⟨fun x => x, fun h => h⟩
/-- Chronological composition: first f, then g. -/
def comp (f : ToleranceMap T S) (g : ToleranceMap S U) : ToleranceMap T U :=
  ⟨fun x => g.toFun (f.toFun x), fun h => g.preserves (f.preserves h)⟩
@[simp] theorem comp_apply (f : ToleranceMap T S) (g : ToleranceMap S U) (x : X) :
    (comp f g).toFun x = g.toFun (f.toFun x) := rfl
@[simp] theorem id_comp (f : ToleranceMap T S) : comp (id T) f = f := by
  apply ext; intro x; rfl
@[simp] theorem comp_id (f : ToleranceMap T S) : comp f (id S) = f := by
  apply ext; intro x; rfl
theorem comp_assoc (f : ToleranceMap T S) (g : ToleranceMap S U)
    (h : ToleranceMap U V) : comp (comp f g) h = comp f (comp g h) := by
  apply ext; intro x; rfl

def inclusion {T S : Tolerance X} (h : ∀ x y, T.r x y → S.r x y) : ToleranceMap T S :=
  ⟨fun x => x, fun {x y} hxy => h x y hxy⟩
end ToleranceMap

structure NonexpansiveMap {X Y : Type} (d : Dissimilarity X) (e : Dissimilarity Y) where
  toFun : X → Y
  bound : ∀ x y, e.dist (toFun x) (toFun y) ≤ d.dist x y

namespace NonexpansiveMap
variable {X Y Z W : Type} {d : Dissimilarity X} {e : Dissimilarity Y}
  {u : Dissimilarity Z} {v : Dissimilarity W}
@[ext] theorem ext {f g : NonexpansiveMap d e}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have he := funext h
  cases f
  cases g
  cases he
  rfl

def id (d : Dissimilarity X) : NonexpansiveMap d d := ⟨fun x => x, fun _ _ => le_rfl⟩
def comp (f : NonexpansiveMap d e) (g : NonexpansiveMap e u) : NonexpansiveMap d u :=
  ⟨fun x => g.toFun (f.toFun x), fun x y => le_trans (g.bound _ _) (f.bound x y)⟩
@[simp] theorem id_comp (f : NonexpansiveMap d e) : comp (id d) f = f := by
  apply ext; intro x; rfl
@[simp] theorem comp_id (f : NonexpansiveMap d e) : comp f (id e) = f := by
  apply ext; intro x; rfl
theorem comp_assoc (f : NonexpansiveMap d e) (g : NonexpansiveMap e u)
    (h : NonexpansiveMap u v) : comp (comp f g) h = comp f (comp g h) := by
  apply ext; intro x; rfl

def atScale (f : NonexpansiveMap d e) (t : Scale) :
    ToleranceMap (d.threshold t) (e.threshold t) :=
  ⟨f.toFun, fun h => le_trans (f.bound _ _) h⟩

@[simp] theorem atScale_comp (f : NonexpansiveMap d e) (g : NonexpansiveMap e u) (t : Scale) :
    (comp f g).atScale t = ToleranceMap.comp (f.atScale t) (g.atScale t) := by
  apply ToleranceMap.ext; intro x; rfl
end NonexpansiveMap

/-- The budget is part of the arrow, not inferred from its underlying vertex function. -/
structure ShiftedMap {X Y : Type} (d : Dissimilarity X) (e : Dissimilarity Y) where
  shift : Scale
  toFun : X → Y
  bound : ∀ x y, e.dist (toFun x) (toFun y) ≤ d.dist x y + shift.val

namespace ShiftedMap
variable {X Y Z W : Type} {d : Dissimilarity X} {e : Dissimilarity Y}
  {u : Dissimilarity Z} {v : Dissimilarity W}
@[ext] theorem ext {f g : ShiftedMap d e} (hs : f.shift = g.shift)
    (hf : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have he := funext hf
  cases f
  cases g
  cases hs
  cases he
  rfl

def id (d : Dissimilarity X) : ShiftedMap d d where
  shift := Scale.zero
  toFun := fun x => x
  bound x y := by simp [Scale.zero]
def comp (f : ShiftedMap d e) (g : ShiftedMap e u) : ShiftedMap d u where
  shift := Scale.add f.shift g.shift
  toFun x := g.toFun (f.toFun x)
  bound x y := by
    have hf := f.bound x y
    have hg := g.bound (f.toFun x) (f.toFun y)
    change u.dist (g.toFun (f.toFun x)) (g.toFun (f.toFun y)) ≤
      d.dist x y + (f.shift.val + g.shift.val)
    linarith
@[simp] theorem comp_shift (f : ShiftedMap d e) (g : ShiftedMap e u) :
    (comp f g).shift = Scale.add f.shift g.shift := rfl
@[simp] theorem id_comp (f : ShiftedMap d e) : comp (id d) f = f := by
  apply ext
  · exact Scale.zero_add _
  · intro x; rfl
@[simp] theorem comp_id (f : ShiftedMap d e) : comp f (id e) = f := by
  apply ext
  · exact Scale.add_zero _
  · intro x; rfl
theorem comp_assoc (f : ShiftedMap d e) (g : ShiftedMap e u)
    (h : ShiftedMap u v) : comp (comp f g) h = comp f (comp g h) := by
  apply ext
  · exact Scale.add_assoc _ _ _
  · intro x; rfl

def relax (f : ShiftedMap d e) (t : Scale) (ht : f.shift.val ≤ t.val) : ShiftedMap d e where
  shift := t
  toFun := f.toFun
  bound x y := le_trans (f.bound x y) (by
    change d.dist x y + f.shift.val ≤ d.dist x y + t.val
    gcongr)

def atScale (f : ShiftedMap d e) (t : Scale) :
    ToleranceMap (d.threshold t) (e.threshold (Scale.add t f.shift)) where
  toFun := f.toFun
  preserves := by
    intro x y h
    exact le_trans (f.bound x y) (by
      change d.dist x y + f.shift.val ≤ t.val + f.shift.val
      gcongr
      exact h)
end ShiftedMap

namespace NonexpansiveMap
variable {X Y Z : Type} {d : Dissimilarity X} {e : Dissimilarity Y} {u : Dissimilarity Z}
def toShifted (f : NonexpansiveMap d e) : ShiftedMap d e where
  shift := Scale.zero
  toFun := f.toFun
  bound x y := by simpa [Scale.zero] using f.bound x y
@[simp] theorem toShifted_comp (f : NonexpansiveMap d e) (g : NonexpansiveMap e u) :
    (comp f g).toShifted = ShiftedMap.comp f.toShifted g.toShifted := by
  apply ShiftedMap.ext
  · exact (Scale.zero_add Scale.zero).symm
  · intro x; rfl
end NonexpansiveMap

instance : CategoryTheory.Category FiniteTolerance where
  Hom T S := ToleranceMap T.tolerance S.tolerance
  id T := ToleranceMap.id T.tolerance
  comp f g := ToleranceMap.comp f g
  id_comp f := ToleranceMap.id_comp f
  comp_id f := ToleranceMap.comp_id f
  assoc f g h := ToleranceMap.comp_assoc f g h

instance : CategoryTheory.Category FiniteDissimilarity where
  Hom d e := NonexpansiveMap d.dissimilarity e.dissimilarity
  id d := NonexpansiveMap.id d.dissimilarity
  comp f g := NonexpansiveMap.comp f g
  id_comp f := NonexpansiveMap.id_comp f
  comp_id f := NonexpansiveMap.comp_id f
  assoc f g h := NonexpansiveMap.comp_assoc f g h

instance : CategoryTheory.Category ShiftedDissimilarity where
  Hom d e := ShiftedMap d.dissimilarity e.dissimilarity
  id d := ShiftedMap.id d.dissimilarity
  comp f g := ShiftedMap.comp f g
  id_comp f := ShiftedMap.id_comp f
  comp_id f := ShiftedMap.comp_id f
  assoc f g h := ShiftedMap.comp_assoc f g h

/-- Evaluation at a fixed scale is an actual functor on strict maps. -/
def thresholdFunctor (t : Scale) : CategoryTheory.Functor FiniteDissimilarity FiniteTolerance where
  obj d := ⟨d.size, d.dissimilarity.threshold t⟩
  map f := f.atScale t
  map_id d := by apply ToleranceMap.ext; intro x; rfl
  map_comp f g := by apply ToleranceMap.ext; intro x; rfl

/-- Preservation at every exact source distance is sufficient; all scales is equivalent. -/
theorem nonexpansive_iff_all_thresholds {X Y : Type}
    (d : Dissimilarity X) (e : Dissimilarity Y) (f : X → Y) :
    (∀ x y, e.dist (f x) (f y) ≤ d.dist x y) ↔
      (∀ t : Scale, ∀ x y, (d.threshold t).r x y → (e.threshold t).r (f x) (f y)) := by
  constructor
  · intro h t x y hp; exact le_trans (h x y) hp
  · intro h x y
    exact h ⟨d.dist x y, d.nonnegative x y⟩ x y le_rfl

theorem shifted_iff_all_thresholds {X Y : Type}
    (d : Dissimilarity X) (e : Dissimilarity Y) (f : X → Y) (eta : Scale) :
    (∀ x y, e.dist (f x) (f y) ≤ d.dist x y + eta.val) ↔
      (∀ t : Scale, ∀ x y, (d.threshold t).r x y →
        (e.threshold (Scale.add t eta)).r (f x) (f y)) := by
  constructor
  · intro h t x y hp
    exact le_trans (h x y) (by
      change d.dist x y + eta.val ≤ t.val + eta.val
      gcongr
      exact hp)
  · intro h x y
    exact h ⟨d.dist x y, d.nonnegative x y⟩ x y le_rfl

/-- Principal family anchor exposes the implemented strict and budgeted compositions. -/
theorem SPT_T0_actual_morphism_normal_form
    {X Y Z : Type} {d : Dissimilarity X} {e : Dissimilarity Y} {u : Dissimilarity Z}
    (f : ShiftedMap d e) (g : ShiftedMap e u) :
    (ShiftedMap.comp f g).shift = Scale.add f.shift g.shift ∧
    (∀ x, (ShiftedMap.comp f g).toFun x = g.toFun (f.toFun x)) ∧
    (∀ x y, u.dist ((ShiftedMap.comp f g).toFun x) ((ShiftedMap.comp f g).toFun y)
      ≤ d.dist x y + (Scale.add f.shift g.shift).val) :=
  ⟨rfl, fun _ => rfl, (ShiftedMap.comp f g).bound⟩

end SurrogatePackaging
