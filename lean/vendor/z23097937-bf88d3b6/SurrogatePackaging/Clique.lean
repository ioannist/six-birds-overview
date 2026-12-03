import SurrogatePackaging.Morphisms

/-! Finite abstract complexes include the empty face and all vertices. No ghost vertices.
The namespace avoids conflict with Mathlib's nonempty-face convention. -/
namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable

structure Complex (X : Type) where
  face : Finset X → Prop
  empty_face : face ∅
  singleton_face : ∀ x, face {x}
  downward : ∀ {s t}, s ⊆ t → face t → face s

namespace Complex
variable {X Y Z W : Type}
@[ext] theorem ext {K L : Complex X} (h : ∀ s, K.face s ↔ L.face s) : K = L := by
  have hf := funext (fun s => propext (h s))
  cases K; cases L; cases hf; rfl

structure Map (K : Complex X) (L : Complex Y) where
  toFun : X → Y
  preserves : ∀ s, K.face s → L.face (s.image toFun)

namespace Map
@[ext] theorem ext {K : Complex X} {L : Complex Y} {f g : Map K L}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hf := funext h
  cases f; cases g; cases hf; rfl
noncomputable def id (K : Complex X) : Map K K where
  toFun := fun x => x
  preserves := by
    classical
    intro s hs
    simpa using hs
noncomputable def comp {K : Complex X} {L : Complex Y} {M : Complex Z}
    (f : Map K L) (g : Map L M) : Map K M where
  toFun x := g.toFun (f.toFun x)
  preserves := by
    classical
    intro s hs
    simpa [Finset.image_image, Function.comp_def] using g.preserves _ (f.preserves s hs)
@[simp] theorem id_comp {K : Complex X} {L : Complex Y} (f : Map K L) :
    comp (id K) f = f := by ext; rfl
@[simp] theorem comp_id {K : Complex X} {L : Complex Y} (f : Map K L) :
    comp f (id L) = f := by ext; rfl
theorem comp_assoc {K : Complex X} {L : Complex Y} {M : Complex Z} {N : Complex W}
    (f : Map K L) (g : Map L M) (h : Map M N) :
    comp (comp f g) h = comp f (comp g h) := by ext; rfl
end Map
end Complex

/-- A finite vertex carrier, including Fin 0. -/
structure FiniteComplex where
  size : ℕ
  complex : Complex (Fin size)

noncomputable instance : CategoryTheory.Category FiniteComplex where
  Hom K L := Complex.Map K.complex L.complex
  id K := Complex.Map.id K.complex
  comp f g := Complex.Map.comp f g
  id_comp f := Complex.Map.id_comp f
  comp_id f := Complex.Map.comp_id f
  assoc f g h := Complex.Map.comp_assoc f g h

noncomputable def clique {X : Type} (T : Tolerance X) : Complex X where
  face s := ∀ x ∈ s, ∀ y ∈ s, T.r x y
  empty_face := by simp
  singleton_face := by
    classical
    intro x a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a; subst b; exact T.refl x
  downward := by intro s t h ht x hx y hy; exact ht x (h hx) y (h hy)

noncomputable def cliqueMap {X Y : Type} {T : Tolerance X} {S : Tolerance Y}
    (f : ToleranceMap T S) : Complex.Map (clique T) (clique S) where
  toFun := f.toFun
  preserves := by
    classical
    intro s hs a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact f.preserves (hs x hx y hy)

noncomputable def cliqueFunctor : CategoryTheory.Functor FiniteTolerance FiniteComplex where
  obj T := ⟨T.size, clique T.tolerance⟩
  map f := cliqueMap f
  map_id _ := by
    apply Complex.Map.ext
    intro x
    rfl
  map_comp _ _ := by
    apply Complex.Map.ext
    intro x
    rfl

/-- This is a simplicial inclusion, not a quotient identification. -/
noncomputable def cliqueInclusion {X : Type} {T S : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y) : Complex.Map (clique T) (clique S) :=
  cliqueMap (ToleranceMap.inclusion h)

end
end SurrogatePackaging
