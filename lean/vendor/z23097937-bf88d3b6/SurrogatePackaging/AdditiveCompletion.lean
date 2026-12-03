import SurrogatePackaging.PathCosts

namespace SurrogatePackaging.PathCompletion
noncomputable section
variable {X Y : Type}

/-- Additive triangle or strong triangle, according to the fixed tensor. -/
def TriangleLaw (m : Mode) (d : Dissimilarity X) : Prop :=
  ∀ x y z, d.dist x z ≤ combine m (d.dist x y) (d.dist y z)

def completion [Fintype X] (m : Mode) (d : Dissimilarity X) : Dissimilarity X where
  dist := distance m d
  nonnegative := distance_nonnegative m d
  symmetric := distance_symmetric m d
  diagonal := distance_diagonal m d

theorem completion_triangle [Fintype X] (m : Mode) (d : Dissimilarity X) :
    TriangleLaw m (completion m d) := distance_triangle m d

abbrev additive [Fintype X] (d : Dissimilarity X) := completion .additive d
abbrev bottleneck [Fintype X] (d : Dissimilarity X) := completion .bottleneck d

/-- Any target satisfying its triangle law is bounded by every source path. -/
theorem endpoint_bound (m : Mode) (d : Dissimilarity X) (e : Dissimilarity Y)
    (he : TriangleLaw m e) (f : NonexpansiveMap d e) (x : X) (l : List X) :
    e.dist (f.toFun x) (f.toFun (finish x l)) ≤ cost m d x l := by
  induction l generalizing x with
  | nil => simp [e.diagonal,cost]
  | cons y l ih =>
    exact le_trans (he _ _ _) (combine_mono m (f.bound x y) (ih y))

/-- The greatest triangle-satisfying dissimilarity pointwise below the input. -/
theorem greatest [Fintype X] (m : Mode) (d e : Dissimilarity X)
    (he : TriangleLaw m e) (h : ∀ x y, e.dist x y ≤ d.dist x y) :
    ∀ x y, e.dist x y ≤ (completion m d).dist x y := by
  intro x y
  obtain ⟨p,hp⟩ := distance_attained m d x y
  have hb := endpoint_bound m d e he ⟨id,h⟩ x p.val.val
  simpa only [id_eq,p.property.2,hp] using hb

theorem recovers [Fintype X] (m : Mode) (d : Dissimilarity X)
    (hd : TriangleLaw m d) : completion m d = d := by
  apply Dissimilarity.ext
  intro x y
  exact le_antisymm (distance_le_input m d x y) (greatest m d d hd (fun _ _ => le_rfl) x y)

theorem recovers_iff [Fintype X] (m : Mode) (d : Dissimilarity X) :
    completion m d = d ↔ TriangleLaw m d := by
  constructor
  · intro h; rw [← h]; exact completion_triangle m d
  · exact recovers m d

@[simp] theorem idempotent [Fintype X] (m : Mode) (d : Dissimilarity X) :
    completion m (completion m d) = completion m d := recovers m _ (completion_triangle m d)

/-- The reflection unit keeps every vertex; it only decreases distances. -/
def unitMap [Fintype X] (m : Mode) (d : Dissimilarity X) :
    NonexpansiveMap d (completion m d) := ⟨id,distance_le_input m d⟩

def extend [Fintype X] (m : Mode) {d : Dissimilarity X} {e : Dissimilarity Y}
    (he : TriangleLaw m e) (f : NonexpansiveMap d e) : NonexpansiveMap (completion m d) e where
  toFun := f.toFun
  bound x y := by
    obtain ⟨p,hp⟩ := distance_attained m d x y
    have h := endpoint_bound m d e he f x p.val.val
    simpa only [p.property.2,hp] using h

/-- Actual hom-set equivalence; uniqueness is literal equality of vertex maps. -/
def reflectionHomEquiv [Fintype X] (m : Mode) (d : Dissimilarity X)
    (e : Dissimilarity Y) (he : TriangleLaw m e) :
    Equiv (NonexpansiveMap (completion m d) e) (NonexpansiveMap d e) where
  toFun f := NonexpansiveMap.comp (unitMap m d) f
  invFun := extend m he
  left_inv f := by apply NonexpansiveMap.ext; intro x; rfl
  right_inv f := by apply NonexpansiveMap.ext; intro x; rfl

theorem extension_unique [Fintype X] (m : Mode) {d : Dissimilarity X} {e : Dissimilarity Y}
    (he : TriangleLaw m e) (f : NonexpansiveMap d e)
    (g : NonexpansiveMap (completion m d) e)
    (hg : NonexpansiveMap.comp (unitMap m d) g = f) : g = extend m he f := by
  apply NonexpansiveMap.ext
  intro x
  exact congrArg (fun a : NonexpansiveMap d e => a.toFun x) hg

def completionMap [Fintype X] [Fintype Y] (m : Mode)
    {d : Dissimilarity X} {e : Dissimilarity Y} (f : NonexpansiveMap d e) :
    NonexpansiveMap (completion m d) (completion m e) :=
  extend m (completion_triangle m e) (NonexpansiveMap.comp f (unitMap m e))

@[simp] theorem completionMap_apply [Fintype X] [Fintype Y] (m : Mode)
    {d : Dissimilarity X} {e : Dissimilarity Y} (f : NonexpansiveMap d e) (x : X) :
    (completionMap m f).toFun x = f.toFun x := rfl

@[simp] theorem completionMap_id [Fintype X] (m : Mode) (d : Dissimilarity X) :
    completionMap m (NonexpansiveMap.id d) = NonexpansiveMap.id (completion m d) := by
  apply NonexpansiveMap.ext; intro x; rfl

@[simp] theorem completionMap_comp [Fintype X] [Fintype Y] {Z : Type} [Fintype Z]
    (m : Mode) {d : Dissimilarity X} {e : Dissimilarity Y} {h : Dissimilarity Z}
    (f : NonexpansiveMap d e) (g : NonexpansiveMap e h) :
    completionMap m (NonexpansiveMap.comp f g) =
    NonexpansiveMap.comp (completionMap m f) (completionMap m g) := by
  apply NonexpansiveMap.ext; intro x; rfl

theorem completion_monotone [Fintype X] (m : Mode) (d e : Dissimilarity X)
    (h : ∀ x y, d.dist x y ≤ e.dist x y) :
    ∀ x y, (completion m d).dist x y ≤ (completion m e).dist x y :=
  (completionMap m (⟨id,h⟩ : NonexpansiveMap e d)).bound

theorem bottleneck_triangle_additive (d : Dissimilarity X) (hd : TriangleLaw .bottleneck d) :
    TriangleLaw .additive d := by
  intro x y z
  exact le_trans (hd x y z) (max_le
    (le_add_of_nonneg_right (d.nonnegative y z))
    (le_add_of_nonneg_left (d.nonnegative x y)))

theorem bottleneck_le_additive [Fintype X] (d : Dissimilarity X) (x y : X) :
    (bottleneck d).dist x y ≤ (additive d).dist x y :=
  greatest .additive d (bottleneck d)
    (bottleneck_triangle_additive _ (completion_triangle .bottleneck d))
    (distance_le_input .bottleneck d) x y

theorem completion_sandwich [Fintype X] (d : Dissimilarity X) (x y : X) :
    (bottleneck d).dist x y ≤ (additive d).dist x y ∧ (additive d).dist x y ≤ d.dist x y :=
  ⟨bottleneck_le_additive d x y,distance_le_input .additive d x y⟩

end
end SurrogatePackaging.PathCompletion
