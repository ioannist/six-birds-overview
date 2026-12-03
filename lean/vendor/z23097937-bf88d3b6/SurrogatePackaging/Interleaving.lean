import SurrogatePackaging.Phase4

/-! Actual diagrams and shifted maps. The generic transport theorem is classical
(Bubenik--Scott, Proposition 3.6); all maps and both composites are constructed here.
An OrderHom, not a numerical label, implements the shift. -/
namespace SurrogatePackaging.Persistence
noncomputable section
open CategoryTheory
universe u v u₁ v₁

structure Diagram (I : Type) [Preorder I] (C : Type u) [Category.{v} C] where
  obj : I → C
  map : ∀ {a b : I}, a ≤ b → (obj a ⟶ obj b)
  map_id : ∀ a, map (a := a) le_rfl = 𝟙 (obj a)
  map_comp : ∀ {a b c : I} (h : a ≤ b) (k : b ≤ c),
    map (le_trans h k) = map h ≫ map k

namespace Diagram
variable {I : Type} [Preorder I] {C : Type u} [Category.{v} C]

def toFunctor (D : Diagram I C) : I ⥤ C where
  obj := D.obj
  map h := D.map (leOfHom h)
  map_id := D.map_id
  map_comp f g := D.map_comp (leOfHom f) (leOfHom g)

def postcompose {E : Type u₁} [Category.{v₁} E]
    (D : Diagram I C) (F : C ⥤ E) : Diagram I E where
  obj t := F.obj (D.obj t)
  map h := F.map (D.map h)
  map_id t := by rw [D.map_id,F.map_id]
  map_comp h k := by rw [D.map_comp,F.map_comp]
end Diagram

structure ShiftTransformation {I : Type} [Preorder I]
    {C : Type u} [Category.{v} C] (D E : Diagram I C) (s : I →o I) where
  app : ∀ t, D.obj t ⟶ E.obj (s t)
  natural : ∀ {a b} (h : a ≤ b),
    D.map h ≫ app b = app a ≫ E.map (s.monotone h)

structure Interleaving {I : Type} [Preorder I]
    {C : Type u} [Category.{v} C] (D E : Diagram I C)
    (s : I →o I) (hs : ∀ t, t ≤ s t) where
  forward : ShiftTransformation D E s
  backward : ShiftTransformation E D s
  forward_backward : ∀ t, forward.app t ≫ backward.app (s t) =
    D.map (le_trans (hs t) (hs (s t)))
  backward_forward : ∀ t, backward.app t ≫ forward.app (s t) =
    E.map (le_trans (hs t) (hs (s t)))

namespace Interleaving
variable {I : Type} [Preorder I] {C : Type u} [Category.{v} C]
  {D E : Diagram I C} {s : I →o I} {hs : ∀ t, t ≤ s t}

def symm (A : Interleaving D E s hs) : Interleaving E D s hs :=
  ⟨A.backward,A.forward,A.backward_forward,A.forward_backward⟩

/-- A target functor preserves the actual two maps, naturality and both equations. -/
def postcompose {B : Type u₁} [Category.{v₁} B]
    (A : Interleaving D E s hs) (F : C ⥤ B) :
    Interleaving (D.postcompose F) (E.postcompose F) s hs where
  forward :=
    { app t := F.map (A.forward.app t)
      natural h := by
        dsimp [Diagram.postcompose]
        rw [← F.map_comp, ← F.map_comp, A.forward.natural] }
  backward :=
    { app t := F.map (A.backward.app t)
      natural h := by
        dsimp [Diagram.postcompose]
        rw [← F.map_comp, ← F.map_comp, A.backward.natural] }
  forward_backward t := by
    dsimp [Diagram.postcompose]
    rw [← F.map_comp,A.forward_backward]
  backward_forward t := by
    dsimp [Diagram.postcompose]
    rw [← F.map_comp,A.backward_forward]
end Interleaving

def scaleShift (k : Scale) : Scale →o Scale where
  toFun t := Scale.add t k
  monotone' := by
    intro a b h
    exact Scale.add_mono_right h k

theorem scaleShift_inflation (k : Scale) (t : Scale) : t ≤ scaleShift k t := by
  change t.val ≤ t.val+k.val
  exact le_add_of_nonneg_right k.property

@[simp] theorem scaleShift_twice (k t : Scale) :
    (scaleShift k (scaleShift k t)).val = t.val + 2*k.val := by
  change (t.val+k.val)+k.val=t.val+2*k.val
  ring

/-- Input table bound; distinct from a kernel bound and from a radius claim. -/
def UniformBound {X : Type} (d e : Dissimilarity X) (k : Scale) : Prop :=
  ∀ x y, |d.dist x y-e.dist x y| ≤ k.val

theorem uniformBound_symm {X : Type} {d e : Dissimilarity X} {k : Scale}
    (h : UniformBound d e k) : UniformBound e d k := by
  intro x y
  simpa only [abs_sub_comm] using h x y

def thresholdPersistence {n : ℕ} (d : Dissimilarity (Fin n)) :
    Diagram Scale FiniteTolerance where
  obj t := ⟨n,d.threshold t⟩
  map h := d.thresholdInclusion h
  map_id := d.thresholdInclusion_refl
  map_comp h k := (d.thresholdInclusion_comp h k).symm

def crossThreshold {X : Type} {d e : Dissimilarity X} {k : Scale}
    (h : UniformBound d e k) (t : Scale) :
    ToleranceMap (d.threshold t) (e.threshold (scaleShift k t)) :=
  ToleranceMap.inclusion (by
    intro x y hxy
    have hb := (abs_sub_le_iff.mp (h x y)).2
    change e.dist x y ≤ t.val+k.val
    change d.dist x y ≤ t.val at hxy
    linarith)

/-- The common-carrier interleaving is CONSTRUCTED from the table inequality. -/
def thresholdInterleaving {n : ℕ} {d e : Dissimilarity (Fin n)} {k : Scale}
    (h : UniformBound d e k) :
    Interleaving (thresholdPersistence d) (thresholdPersistence e)
      (scaleShift k) (scaleShift_inflation k) where
  forward :=
    { app := crossThreshold h
      natural h := by apply ToleranceMap.ext; intro x; rfl }
  backward :=
    { app := crossThreshold (uniformBound_symm h)
      natural h := by apply ToleranceMap.ext; intro x; rfl }
  forward_backward t := by apply ToleranceMap.ext; intro x; rfl
  backward_forward t := by apply ToleranceMap.ext; intro x; rfl

/-- Principal constructive statement: arbitrary target functors get BOTH maps. -/
def SPT_T8_functor_interleaving {n : ℕ} {d e : Dissimilarity (Fin n)} {k : Scale}
    (h : UniformBound d e k) {C : Type u₁} [Category.{v₁} C] (F : FiniteTolerance ⥤ C) :
    Interleaving ((thresholdPersistence d).postcompose F)
      ((thresholdPersistence e).postcompose F) (scaleShift k) (scaleShift_inflation k) :=
  (thresholdInterleaving h).postcompose F

end
end SurrogatePackaging.Persistence
