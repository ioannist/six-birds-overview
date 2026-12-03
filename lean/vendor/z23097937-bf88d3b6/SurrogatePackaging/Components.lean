import SurrogatePackaging.Adapters.Paper3
import SurrogatePackaging.FlagUniversal

namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X Y Z : Type}

def discreteTolerance (Y : Type) : Tolerance Y where
  r := Eq
  refl := Eq.refl
  symm := Eq.symm

/-- P3's exact quotient, not a newly defined relation. -/
abbrev Component (T : Tolerance X) := Paper3.Component T
abbrev componentProjection (T : Tolerance X) := Paper3.componentProjection T
abbrev componentMap {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :=
  Paper3.componentMap f

theorem path_constant (T : Tolerance X) (f : ToleranceMap T (discreteTolerance Y))
    {x y : X} (p : QuotientAtlas.Tolerance.Path T x y) : f.toFun x = f.toFun y := by
  induction p with
  | refl x => rfl
  | edge h => exact f.preserves h
  | trans p q hp hq => exact hp.trans hq

def componentDescend (T : Tolerance X) (f : ToleranceMap T (discreteTolerance Y)) :
    Component T → Y :=
  Quotient.lift f.toFun (fun _ _ h => path_constant T f
    (QuotientAtlas.Tolerance.exactRepair_implies_path h))

@[simp] theorem componentDescend_projection (T : Tolerance X)
    (f : ToleranceMap T (discreteTolerance Y)) (x : X) :
    componentDescend T f (componentProjection T x) = f.toFun x := rfl

theorem componentDescend_unique (T : Tolerance X)
    (f : ToleranceMap T (discreteTolerance Y)) (g : Component T → Y)
    (hg : ∀ x, g (componentProjection T x) = f.toFun x) : g = componentDescend T f := by
  funext c
  obtain ⟨x,rfl⟩ := Paper3.componentProjection_surjective T c
  exact hg x

def componentHomEquiv (T : Tolerance X) (Y : Type) :
    Equiv (Component T → Y) (ToleranceMap T (discreteTolerance Y)) where
  toFun g := ⟨fun x => g (componentProjection T x), by
    intro x y h
    exact congrArg g (Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair
      (QuotientAtlas.Tolerance.Path.edge h)))⟩
  invFun := componentDescend T
  left_inv g := by funext c; refine Quotient.inductionOn c ?_; intro x; rfl
  right_inv f := by ext; rfl

theorem componentHomEquiv_natural_pre {T : Tolerance X} {S : Tolerance Y}
    (f : ToleranceMap T S) (g : Component S → Z) :
    componentHomEquiv T Z (g ∘ componentMap f) =
      ToleranceMap.comp f (componentHomEquiv S Z g) := by ext; rfl

theorem componentHomEquiv_natural_post (T : Tolerance X) (g : Component T → Y)
    (h : Y → Z) :
    (componentHomEquiv T Z (h ∘ g)).toFun = h ∘ (componentHomEquiv T Y g).toFun := rfl

def componentFunctor : CategoryTheory.Functor FiniteTolerance (Type) where
  obj T := Component T.tolerance
  map f := componentMap f
  map_id T := Paper3.componentMap_id T.tolerance
  map_comp f g := Paper3.componentMap_comp f g

theorem SPT_T2_component_reflection (T : Tolerance X)
    (f : ToleranceMap T (discreteTolerance Y)) :
    _root_.ExistsUnique (fun g : Component T → Y =>
      ∀ x, g (componentProjection T x) = f.toFun x) := by
  refine ⟨componentDescend T f, fun _ => rfl, ?_⟩
  intro g hg; exact componentDescend_unique T f g hg

/-- Nonempty faces at transitive input lie in exactly one equivalence class.
The empty face is shared by all component simplices and is not counted as a vertex. -/
theorem transitive_clique_face (T : Tolerance X)
    (ht : QuotientAtlas.Tolerance.IsTransitive T) (s : Finset X) :
    (clique T).face s ↔ ∀ x ∈ s, ∀ y ∈ s,
      componentProjection T x = componentProjection T y := by
  constructor
  · intro hs x hx y hy
    exact Quotient.sound ((Paper3.exact_recovery T ht x y).mpr (hs x hx y hy))
  · intro hs x hx y hy
    exact (Paper3.exact_recovery T ht x y).mp (Quotient.exact (hs x hx y hy))
end
end SurrogatePackaging
