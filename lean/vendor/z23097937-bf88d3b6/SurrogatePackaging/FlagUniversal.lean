import SurrogatePackaging.Clique

namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
open Complex
variable {X Y Z : Type}

def skeleton (K : Complex X) : Tolerance X where
  r x y := K.face {x,y}
  refl x := by simpa using K.singleton_face x
  symm := by intro x y h; simpa [Finset.pair_comm] using h

def skeletonMap {K : Complex X} {L : Complex Y} (f : Complex.Map K L) :
    ToleranceMap (skeleton K) (skeleton L) where
  toFun := f.toFun
  preserves := by intro x y h; simpa using f.preserves {x,y} h

def skeletonFunctor : CategoryTheory.Functor FiniteComplex FiniteTolerance where
  obj K := ⟨K.size, skeleton K.complex⟩
  map f := skeletonMap f
  map_id _ := by
    apply ToleranceMap.ext
    intro x
    rfl
  map_comp _ _ := by
    apply ToleranceMap.ext
    intro x
    rfl

@[simp] theorem skeleton_clique (T : Tolerance X) : skeleton (clique T) = T := by
  apply Tolerance.ext
  intro x y
  constructor
  · intro h; exact h x (by simp) y (by simp)
  · intro h a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact T.refl _
    · exact h
    · exact T.symm h
    · exact T.refl _

/-- The hom-set bijection of Skeleton_1 left-adjoint to Clique.
Both directions keep the vertex map exactly, including vertex identifications. -/
def flagHomEquiv (K : Complex X) (T : Tolerance Y) :
    Equiv (Complex.Map K (clique T)) (ToleranceMap (skeleton K) T) where
  toFun f := ⟨f.toFun, by
    intro x y h
    exact f.preserves {x,y} h (f.toFun x) (by simp) (f.toFun y) (by simp)⟩
  invFun f := ⟨f.toFun, by
    intro s hs a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact f.preserves (K.downward (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption) hs)⟩
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl

theorem flagHomEquiv_natural_pre {K : Complex X} {L : Complex Y}
    (u : Complex.Map K L) (T : Tolerance Z) (f : Complex.Map L (clique T)) :
    flagHomEquiv K T (Complex.Map.comp u f) =
      ToleranceMap.comp (skeletonMap u) (flagHomEquiv L T f) := by ext; rfl

theorem flagHomEquiv_natural_post (K : Complex X) {T : Tolerance Y} {S : Tolerance Z}
    (f : Complex.Map K (clique T)) (v : ToleranceMap T S) :
    flagHomEquiv K S (Complex.Map.comp f (cliqueMap v)) =
      ToleranceMap.comp (flagHomEquiv K T f) v := by ext; rfl

def flagUnit (K : Complex X) : Complex.Map K (clique (skeleton K)) :=
  (flagHomEquiv K (skeleton K)).symm (ToleranceMap.id _)

def IsFlag (K : Complex X) : Prop :=
  ∀ s, (∀ x ∈ s, ∀ y ∈ s, K.face {x,y}) → K.face s

theorem flag_recovery_iff (K : Complex X) : clique (skeleton K) = K ↔ IsFlag K := by
  constructor
  · intro h s hs; rw [← h]; exact hs
  · intro h
    apply Complex.ext
    intro s
    constructor
    · exact h s
    · intro hs x hx y hy
      exact K.downward (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption) hs

/-- General complexes need not equal their flag completion. This is a true adjunction,
not an equivalence of all simplicial complexes with graphs. -/
theorem SPT_T2_flag_universal_property (K : Complex X) (T : Tolerance Y) :
    Nonempty (Equiv (Complex.Map K (clique T)) (ToleranceMap (skeleton K) T)) :=
  ⟨flagHomEquiv K T⟩
end
end SurrogatePackaging
