import SurrogatePackaging.EnrichedAdapters

namespace SurrogatePackaging.PathCompletion
noncomputable section
variable {X Y Z : Type}

def ZeroSeparated (d : Dissimilarity X) : Prop := ∀ x y, d.dist x y = 0 → x = y

def zeroSetoid (d : Dissimilarity X) (hd : TriangleLaw .additive d) : Setoid X where
  r x y := d.dist x y = 0
  iseqv := {
    refl := d.diagonal
    symm := by intro x y h; rw [d.symmetric y x]; exact h
    trans := by
      intro x y z hxy hyz
      have h := hd x y z
      change d.dist x z ≤ d.dist x y + d.dist y z at h
      rw [hxy,hyz,add_zero] at h
      exact le_antisymm h (d.nonnegative x z) }

abbrev SeparatedPoints (d : Dissimilarity X) (hd : TriangleLaw .additive d) := Quotient (zeroSetoid d hd)
def sepProjection (d : Dissimilarity X) (hd : TriangleLaw .additive d) : X → SeparatedPoints d hd := Quotient.mk _

theorem zero_distance_invariant (d : Dissimilarity X) (hd : TriangleLaw .additive d)
    {x x' y y' : X} (hx : d.dist x x'=0) (hy : d.dist y y'=0) :
    d.dist x y = d.dist x' y' := by
  have a := hd x x' y
  have b := hd x' y' y
  have c := hd x' x y'
  have e := hd x y y'
  have hx' : d.dist x' x=0 := by rw [d.symmetric]; exact hx
  have hy' : d.dist y' y=0 := by rw [d.symmetric]; exact hy
  change d.dist x y ≤ d.dist x x' + d.dist x' y at a
  change d.dist x' y ≤ d.dist x' y' + d.dist y' y at b
  change d.dist x' y' ≤ d.dist x' x + d.dist x y' at c
  change d.dist x y' ≤ d.dist x y + d.dist y y' at e
  rw [hx] at a;rw [hy'] at b;rw [hx'] at c;rw [hy] at e
  linarith

def separatedDistance (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    SeparatedPoints d hd → SeparatedPoints d hd → ℚ :=
  Quotient.lift₂ d.dist (by intro a b c e ha hb; exact zero_distance_invariant d hd ha hb)

@[simp] theorem separatedDistance_projection (d : Dissimilarity X) (hd : TriangleLaw .additive d)
    (x y : X) : separatedDistance d hd (sepProjection d hd x) (sepProjection d hd y)=d.dist x y := rfl

def separated (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    Dissimilarity (SeparatedPoints d hd) where
  dist := separatedDistance d hd
  nonnegative a b := Quotient.inductionOn₂ a b d.nonnegative
  symmetric a b := Quotient.inductionOn₂ a b d.symmetric
  diagonal a := Quotient.inductionOn a d.diagonal

theorem separated_triangle (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    TriangleLaw .additive (separated d hd) := by
  intro a b c
  exact Quotient.inductionOn₃ a b c hd

theorem separated_is_separated (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    ZeroSeparated (separated d hd) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  exact Quotient.sound h

theorem separated_ultra (d : Dissimilarity X) (hd : TriangleLaw .additive d)
    (hu : TriangleLaw .bottleneck d) : TriangleLaw .bottleneck (separated d hd) := by
  intro a b c;exact Quotient.inductionOn₃ a b c hu

def sepUnit (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    NonexpansiveMap d (separated d hd) := ⟨sepProjection d hd,fun _ _ => le_rfl⟩

def sepDescend (d : Dissimilarity X) (hd : TriangleLaw .additive d)
    (e : Dissimilarity Y) (he : ZeroSeparated e) (f : NonexpansiveMap d e) :
    NonexpansiveMap (separated d hd) e where
  toFun := Quotient.lift f.toFun (by
    intro x y h
    apply he
    change d.dist x y = 0 at h
    have hf := f.bound x y
    rw [h] at hf
    exact le_antisymm hf (e.nonnegative _ _))
  bound a b := Quotient.inductionOn₂ a b (fun x y => f.bound x y)

def separationHomEquiv (d : Dissimilarity X) (hd : TriangleLaw .additive d)
    (e : Dissimilarity Y) (he : ZeroSeparated e) :
    Equiv (NonexpansiveMap (separated d hd) e) (NonexpansiveMap d e) where
  toFun g := NonexpansiveMap.comp (sepUnit d hd) g
  invFun := sepDescend d hd e he
  left_inv g := by
    apply NonexpansiveMap.ext;intro a
    exact Quotient.inductionOn a (fun _ => rfl)
  right_inv f := by apply NonexpansiveMap.ext;intro x;rfl

def separatedMap {d : Dissimilarity X} {e : Dissimilarity Y}
    (hd : TriangleLaw .additive d) (he : TriangleLaw .additive e)
    (f : NonexpansiveMap d e) : NonexpansiveMap (separated d hd) (separated e he) :=
  sepDescend d hd (separated e he) (separated_is_separated e he)
    (NonexpansiveMap.comp f (sepUnit e he))

@[simp] theorem separatedMap_projection {d : Dissimilarity X} {e : Dissimilarity Y}
    (hd : TriangleLaw .additive d) (he : TriangleLaw .additive e)
    (f : NonexpansiveMap d e) (x : X) :
    (separatedMap hd he f).toFun (sepProjection d hd x)=sepProjection e he (f.toFun x) := rfl

theorem separatedMap_id (d : Dissimilarity X) (hd : TriangleLaw .additive d) :
    separatedMap hd hd (NonexpansiveMap.id d)=NonexpansiveMap.id (separated d hd) := by
  apply NonexpansiveMap.ext;intro a
  exact Quotient.inductionOn a (fun _ => rfl)

theorem separatedMap_comp {d : Dissimilarity X} {e : Dissimilarity Y} {u : Dissimilarity Z}
    (hd : TriangleLaw .additive d) (he : TriangleLaw .additive e) (hu : TriangleLaw .additive u)
    (f : NonexpansiveMap d e) (g : NonexpansiveMap e u) :
    separatedMap hd hu (NonexpansiveMap.comp f g)=
      NonexpansiveMap.comp (separatedMap hd he f) (separatedMap he hu g) := by
  apply NonexpansiveMap.ext;intro a
  exact Quotient.inductionOn a (fun _ => rfl)
end
end SurrogatePackaging.PathCompletion
