import SurrogatePackaging.CompletionStability

/-! Actual rational finite nonexpansive reflections. The additive tensor is +;
the bottleneck tensor is max; enrichment uses the reverse numerical order.
This is not a claim that finite rational values form a complete quantale,
and neither path reflection is a Cauchy completion. -/
namespace SurrogatePackaging.PathCompletion
noncomputable section
open CategoryTheory

structure FiniteTriangle (m : Mode) where
  size : ℕ
  dissimilarity : Dissimilarity (Fin size)
  triangle : TriangleLaw m dissimilarity

instance triangleCategory (m : Mode) : Category (FiniteTriangle m) where
  Hom d e := NonexpansiveMap d.dissimilarity e.dissimilarity
  id d := NonexpansiveMap.id d.dissimilarity
  comp f g := NonexpansiveMap.comp f g
  id_comp f := NonexpansiveMap.id_comp f
  comp_id f := NonexpansiveMap.comp_id f
  assoc f g h := NonexpansiveMap.comp_assoc f g h

def forgetTriangle (m : Mode) : FiniteTriangle m ⥤ FiniteDissimilarity where
  obj d := ⟨d.size,d.dissimilarity⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def completionFunctor (m : Mode) : FiniteDissimilarity ⥤ FiniteTriangle m where
  obj d := ⟨d.size,completion m d.dissimilarity,completion_triangle m d.dissimilarity⟩
  map f := completionMap m f
  map_id d := completionMap_id m d.dissimilarity
  map_comp f g := completionMap_comp m f g

def reflectionUnit (m : Mode) : 𝟭 FiniteDissimilarity ⟶ completionFunctor m ⋙ forgetTriangle m where
  app d := unitMap m d.dissimilarity
  naturality := by
    intro X Y f
    apply NonexpansiveMap.ext
    intro x
    rfl

def reflectionHom (m : Mode) (d : FiniteDissimilarity) (e : FiniteTriangle m) :
    Equiv ((completionFunctor m).obj d ⟶ e) (d ⟶ (forgetTriangle m).obj e) :=
  reflectionHomEquiv m d.dissimilarity e.dissimilarity e.triangle

theorem reflection_natural_pre (m : Mode) {d d' : FiniteDissimilarity}
    (f : d' ⟶ d) (e : FiniteTriangle m) (g : (completionFunctor m).obj d ⟶ e) :
    reflectionHom m d' e ((completionFunctor m).map f ≫ g) =
    f ≫ reflectionHom m d e g := by
  apply NonexpansiveMap.ext; intro x; rfl

theorem reflection_natural_post (m : Mode) (d : FiniteDissimilarity)
    {e e' : FiniteTriangle m} (f : e ⟶ e') (g : (completionFunctor m).obj d ⟶ e) :
    reflectionHom m d e' (g ≫ f) = reflectionHom m d e g ≫ (forgetTriangle m).map f := by
  apply NonexpansiveMap.ext; intro x; rfl

/-- Numeric enriched composition is literally the supplied/proved triangle
inequality in reverse order. Identity uses the actual zero diagonal. -/
theorem enriched_composition (m : Mode) (d : FiniteTriangle m) (x y z : Fin d.size) :
    combine m (d.dissimilarity.dist x y) (d.dissimilarity.dist y z) ≥
      d.dissimilarity.dist x z := d.triangle x y z

theorem enriched_identity (m : Mode) (d : FiniteTriangle m) (x : Fin d.size) :
    0 ≥ d.dissimilarity.dist x x := (d.dissimilarity.diagonal x).le

/-- Idempotent recovery plus natural hom-equivalence is the precise reflection
claim. No free assertion of a universal 'factor up to tolerance' appears. -/
theorem SPT_T6_reflection (m : Mode) (d : FiniteDissimilarity) (e : FiniteTriangle m) :
    Nonempty (Equiv ((completionFunctor m).obj d ⟶ e) (d ⟶ (forgetTriangle m).obj e)) :=
  ⟨reflectionHom m d e⟩
end
end SurrogatePackaging.PathCompletion
