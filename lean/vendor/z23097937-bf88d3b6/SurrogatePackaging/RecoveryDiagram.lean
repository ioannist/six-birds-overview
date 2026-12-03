import SurrogatePackaging.Separation
import SurrogatePackaging.BlockAlgebra
import SurrogatePackaging.TopologyDiagrams

/-! The recovery diagram has two variances. H0 and components are covariant;
functions on components and block-scalar centers are contravariant. Center
pullback is NOT restriction of the all-map incidence pushforward. -/
namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
open CategoryTheory

namespace Recovery
set_option synthInstance.maxHeartbeats 200000
variable {X Y Z : Type}

/-- Two tolerances with the same finite-path relation have canonically
isomorphic component quotients. Both maps retain representatives. -/
def componentEquiv {T S : Tolerance X}
    (h : ∀ x y, QuotientAtlas.Tolerance.Path T x y ↔ QuotientAtlas.Tolerance.Path S x y) :
    _root_.Equiv (Component T) (Component S) where
  toFun := Quotient.lift (componentProjection S) (by
    intro x y hp
    exact Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair
      ((h x y).mp (QuotientAtlas.Tolerance.exactRepair_implies_path hp))))
  invFun := Quotient.lift (componentProjection T) (by
    intro x y hp
    exact Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair
      ((h x y).mpr (QuotientAtlas.Tolerance.exactRepair_implies_path hp))))
  left_inv a := Quotient.inductionOn a (fun _ => rfl)
  right_inv a := Quotient.inductionOn a (fun _ => rfl)

@[simp] theorem componentEquiv_projection {T S : Tolerance X}
    (h : ∀ x y, QuotientAtlas.Tolerance.Path T x y ↔ QuotientAtlas.Tolerance.Path S x y)
    (x : X) : componentEquiv h (componentProjection T x)=componentProjection S x := rfl

def completionComponentEquiv [Fintype X] (m : PathCompletion.Mode)
    (d : Dissimilarity X) (e : Scale) :
    _root_.Equiv (Component ((PathCompletion.completion m d).threshold e))
      (Component (d.threshold e)) :=
  componentEquiv (PathCompletion.completion_path_iff m d e)

/-- Naturality for actual cross-carrier nonexpansive maps. -/
theorem completionComponent_natural [Fintype X] [Fintype Y]
    (m : PathCompletion.Mode) {d : Dissimilarity X} {e : Dissimilarity Y}
    (f : NonexpansiveMap d e) (s : Scale) :
    completionComponentEquiv m e s ∘
      componentMap ((PathCompletion.completionMap m f).atScale s) =
    componentMap (f.atScale s) ∘ completionComponentEquiv m d s := by
  funext a
  exact Quotient.inductionOn a (fun _ => rfl)

/-- Naturality along increasing scale has the same representative identity. -/
theorem completionComponent_scale [Fintype X] (m : PathCompletion.Mode)
    (d : Dissimilarity X) {s t : Scale} (h : s.val ≤ t.val) :
    completionComponentEquiv m d t ∘
      componentMap (ToleranceMap.inclusion ((PathCompletion.completion m d).threshold_nested h)) =
    componentMap (ToleranceMap.inclusion (d.threshold_nested h)) ∘ completionComponentEquiv m d s := by
  funext a; exact Quotient.inductionOn a (fun _ => rfl)

/-- Actual separation quotients of both completions recover the components
of the raw zero tolerance, including a nontransitive raw zero relation. -/
def zeroComponentEquiv [Fintype X] (m : PathCompletion.Mode) (d : Dissimilarity X) :
    _root_.Equiv (PathCompletion.SeparatedPoints (PathCompletion.completion m d)
      (by cases m
          · exact PathCompletion.completion_triangle .additive d
          · exact PathCompletion.bottleneck_triangle_additive _
              (PathCompletion.completion_triangle .bottleneck d)))
      (Component (d.threshold Scale.zero)) where
  toFun := Quotient.lift (componentProjection (d.threshold Scale.zero)) (by
    intro x y h
    exact (PathCompletion.completion_zero_iff_component m d x y).mp h)
  invFun := Quotient.lift (fun x => Quotient.mk _ x) (by
    intro x y h
    apply Quotient.sound
    exact (PathCompletion.completion_zero_iff_component m d x y).mpr (Quotient.sound h))
  left_inv a := Quotient.inductionOn a (fun _ => rfl)
  right_inv a := Quotient.inductionOn a (fun _ => rfl)

/-- Pullback of complex quotient functions, contravariant under every tolerance map. -/
def componentFunctionPull {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    (Component S → ℂ) →ₐ[ℂ] (Component T → ℂ) where
  toFun u := u ∘ componentMap f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem componentFunctionPull_id (T : Tolerance X) :
    componentFunctionPull (ToleranceMap.id T)=AlgHom.id ℂ (Component T → ℂ) := by
  ext u c
  simp [componentFunctionPull,Paper3.componentMap_id]

theorem componentFunctionPull_comp {T : Tolerance X} {S : Tolerance Y} {U : Tolerance Z}
    (f : ToleranceMap T S) (g : ToleranceMap S U) :
    componentFunctionPull (ToleranceMap.comp f g)=
      (componentFunctionPull f).comp (componentFunctionPull g) := by
  ext u c
  simp [componentFunctionPull,Paper3.componentMap_comp,Function.comp_def]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A separate contravariant map on block-scalar centers, transported through
actual algebra equivalences. It is not V_f A V_f*. -/
def centerPull {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    MatrixSupport.center S →ₐ[ℂ] MatrixSupport.center T :=
  (MatrixSupport.centerEquiv T).toAlgHom.comp
    ((componentFunctionPull f).comp (MatrixSupport.centerEquiv S).symm.toAlgHom)

theorem center_naturality {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S)
    (u : Component S → ℂ) :
    centerPull f (MatrixSupport.centerEquiv S u)=
      MatrixSupport.centerEquiv T (componentFunctionPull f u) := by
  simp [centerPull]

theorem centerPull_id (T : Tolerance X) :
    centerPull (ToleranceMap.id T)=AlgHom.id ℂ (MatrixSupport.center T) := by
  ext A
  simp [centerPull,componentFunctionPull_id]

theorem centerPull_comp {W : Type} [Fintype W] [DecidableEq W]
    {T : Tolerance X} {S : Tolerance Y} {U : Tolerance W}
    (f : ToleranceMap T S) (g : ToleranceMap S U) :
    centerPull (ToleranceMap.comp f g)=(centerPull f).comp (centerPull g) := by
  ext A
  simp [centerPull,componentFunctionPull_comp]

/-- On a fixed carrier, a relation enlargement gives reverse *literal*
center inclusion. On matrices the pullback has the same entries. -/
theorem center_inclusion_identity {T S : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y) (A : MatrixSupport.center S) :
    (centerPull (ToleranceMap.inclusion h) A).val=A.val := by
  ext x y
  by_cases he : x=y
  · subst y
    simp [centerPull,componentFunctionPull,MatrixSupport.centerEquiv,
      MatrixSupport.classDiagonal,Paper3.componentMap_on_representative,
      MatrixSupport.centerValue_on_vertex]
    change A.val x x = A.val x x
    rfl
  · have h0 := MatrixSupport.center_offdiag S A he
    simp [centerPull,MatrixSupport.centerEquiv,MatrixSupport.classDiagonal,Matrix.diagonal,he,h0]

theorem center_antitone {T S : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y) : MatrixSupport.center S ≤ MatrixSupport.center T := by
  intro A hA
  let a : MatrixSupport.center S := ⟨A,hA⟩
  have hp := (centerPull (ToleranceMap.inclusion h) a).property
  simpa only [center_inclusion_identity h a] using hp

/-- This is the actual H0 square from Phase 2, retained as the covariant
horizontal branch of the combined recovery diagram. -/
theorem h0_recovery_square {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    (H0.toComponents S).comp (homologyMap (cliqueMap f) 0)=
      (H0.freeComponentMap f).comp (H0.toComponents T) := H0.naturality f

/-- An explicit contravariant algebra category, avoiding hidden forward maps
on centers. Objects and maps are actual complex algebras and homomorphisms. -/
def quotientFunctionFunctor : FiniteToleranceᵒᵖ ⥤ AlgCat ℂ where
  obj T := AlgCat.of ℂ (Component T.unop.tolerance → ℂ)
  map f := AlgCat.ofHom (componentFunctionPull f.unop)
  map_id T := by
    apply AlgCat.hom_ext
    exact componentFunctionPull_id T.unop.tolerance
  map_comp f g := by
    apply AlgCat.hom_ext
    exact componentFunctionPull_comp g.unop f.unop

/-- Centers themselves can be represented in the same opposite category;
the maps are centerPull rather than incidence pushforward. -/
def centerFunctor : FiniteToleranceᵒᵖ ⥤ AlgCat ℂ where
  obj T := AlgCat.of ℂ (MatrixSupport.center T.unop.tolerance)
  map f := AlgCat.ofHom (centerPull f.unop)
  map_id T := by apply AlgCat.hom_ext; exact centerPull_id T.unop.tolerance
  map_comp f g := by apply AlgCat.hom_ext; exact centerPull_comp g.unop f.unop

/-- Natural algebra isomorphism, with contravariance already built into both domains. -/
def centerNaturalIso : quotientFunctionFunctor ≅ centerFunctor :=
  NatIso.ofComponents (fun T =>
    { hom := AlgCat.ofHom (MatrixSupport.centerEquiv T.unop.tolerance).toAlgHom
      inv := AlgCat.ofHom (MatrixSupport.centerEquiv T.unop.tolerance).symm.toAlgHom
      hom_inv_id := by apply AlgCat.hom_ext; ext u c; simp
      inv_hom_id := by apply AlgCat.hom_ext; ext A; simp }) (by
      intro T S f
      apply AlgCat.hom_ext
      ext u
      exact (center_naturality f.unop u).symm)

end Recovery
end
end SurrogatePackaging
