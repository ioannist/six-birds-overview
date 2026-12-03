import ResourceAccessibility.Basic

namespace ResourceAccessibility.Semantic

structure DescentProblem (X Q Y : Type) where
  publicLens : X → Q
  target : X → Y

abbrev Reached {X Q Y : Type} (p : DescentProblem X Q Y) :=
  {q : Q // ∃ x : X, p.publicLens x = q}

def reachedProjection {X Q Y : Type} (p : DescentProblem X Q Y) (x : X) : Reached p :=
  ⟨p.publicLens x, ⟨x, rfl⟩⟩

abbrev PublicFactor {X Q Y : Type} (p : DescentProblem X Q Y) := Reached p → Y

def Correct {X Q Y : Type} (p : DescentProblem X Q Y) (f : PublicFactor p) : Prop :=
  ∀ x : X, f (reachedProjection p x) = p.target x

def Factors {X Q Y : Type} (p : DescentProblem X Q Y) : Prop :=
  ∃ f : PublicFactor p, Correct p f

def FiberConstant {X Q Y : Type} (p : DescentProblem X Q Y) : Prop :=
  ∀ x x' : X, p.publicLens x = p.publicLens x' → p.target x = p.target x'

def SplitPair {X Q Y : Type} (p : DescentProblem X Q Y) (x x' : X) : Prop :=
  p.publicLens x = p.publicLens x' ∧ p.target x ≠ p.target x'

def HasSplitPair {X Q Y : Type} (p : DescentProblem X Q Y) : Prop :=
  ∃ x x' : X, SplitPair p x x'

theorem correct_implies_fiberConstant {X Q Y : Type}
    (p : DescentProblem X Q Y) (f : PublicFactor p) (hf : Correct p f) :
    FiberConstant p := by
  intro x x' hq
  have hr : reachedProjection p x = reachedProjection p x' := by
    apply Subtype.ext
    exact hq
  calc
    p.target x = f (reachedProjection p x) := by symm; exact hf x
    _ = f (reachedProjection p x') := congrArg f hr
    _ = p.target x' := hf x'

end ResourceAccessibility.Semantic
