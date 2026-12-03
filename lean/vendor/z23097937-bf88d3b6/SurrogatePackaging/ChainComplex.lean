import SurrogatePackaging.Homology

namespace SurrogatePackaging
noncomputable section
open CategoryTheory

/-- An actual nonnegative F2 chain complex, with its zero-composite proof.
The field d n is C_(n+1) -> C_n; there is no augmented degree -1. -/
structure F2ChainComplex where
  obj : ℕ → F2Space
  d : (n : ℕ) → (obj (n+1)).carrier →ₗ[F2] (obj n).carrier
  square : ∀ n, (d n).comp (d (n+1)) = 0

namespace F2ChainComplex
structure Hom (C D : F2ChainComplex) where
  app : (n : ℕ) → (C.obj n).carrier →ₗ[F2] (D.obj n).carrier
  comm : ∀ n, (D.d n).comp (app (n+1)) = (app n).comp (C.d n)

namespace Hom
@[ext] theorem ext {C D : F2ChainComplex} {f g : Hom C D}
    (h : ∀ n, f.app n = g.app n) : f = g := by
  have he := funext h
  cases f; cases g; cases he; rfl

def id (C : F2ChainComplex) : Hom C C where
  app _ := LinearMap.id
  comm _ := by ext c; rfl

def comp {C D E : F2ChainComplex} (f : Hom C D) (g : Hom D E) : Hom C E where
  app n := (g.app n).comp (f.app n)
  comm n := by
    ext c
    have hg := LinearMap.congr_fun (g.comm n) (f.app (n+1) c)
    have hf := LinearMap.congr_fun (f.comm n) c
    have hgf := hg.trans (congrArg (g.app n) hf)
    simpa only [LinearMap.comp_apply] using hgf
end Hom

instance : Category F2ChainComplex where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp f := by ext n c; rfl
  comp_id f := by ext n c; rfl
  assoc f g h := by ext n c; rfl
end F2ChainComplex

/-- The complete chain object is constructed from faces, not an input certificate. -/
def simplicialChainComplex {X : Type} (K : Complex X) : F2ChainComplex where
  obj n := ⟨Chain K n⟩
  d := Chain.boundary K
  square n := by
    apply LinearMap.ext
    intro c
    exact Chain.boundary_squared K n c

def simplicialChainMap {X Y : Type} {K : Complex X} {L : Complex Y}
    (f : Complex.Map K L) : F2ChainComplex.Hom (simplicialChainComplex K) (simplicialChainComplex L) where
  app := Chain.map f
  comm n := by ext c; exact (Chain.map_boundary f n c).symm

def chainFunctor : FiniteComplex ⥤ F2ChainComplex where
  obj K := simplicialChainComplex K.complex
  map f := simplicialChainMap f
  map_id K := by
    apply F2ChainComplex.Hom.ext
    intro n
    exact Chain.map_id K.complex n
  map_comp f g := by
    apply F2ChainComplex.Hom.ext
    intro n
    exact Chain.map_comp f g n

def toleranceChainFunctor : FiniteTolerance ⥤ F2ChainComplex := cliqueFunctor ⋙ chainFunctor

end
end SurrogatePackaging
