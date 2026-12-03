import ResourceAccessibility.Semantic.Reached

namespace ResourceAccessibility.Semantic

/-- Fiber constancy constructs the unique factor on the reached public image. -/
theorem fiberConstant_implies_factors {X Q Y : Type}
    (p : DescentProblem X Q Y) (hconstant : FiberConstant p) : Factors p := by
  classical
  let f : PublicFactor p := fun q => p.target (Classical.choose q.property)
  refine ⟨f, ?_⟩
  intro x
  unfold f
  have hRepresentative :
      p.publicLens (Classical.choose (reachedProjection p x).property) = p.publicLens x :=
    Classical.choose_spec (reachedProjection p x).property
  exact hconstant (Classical.choose (reachedProjection p x).property) x hRepresentative

/-- Correct public factorization is exactly fiber constancy. -/
theorem factors_iff_fiberConstant {X Q Y : Type} (p : DescentProblem X Q Y) :
    Factors p ↔ FiberConstant p := by
  constructor
  · rintro ⟨f, hf⟩
    exact correct_implies_fiberConstant p f hf
  · exact fiberConstant_implies_factors p

/-- Any two correct factors agree on the reached image. -/
theorem factor_unique_on_reached {X Q Y : Type}
    (p : DescentProblem X Q Y) (f g : PublicFactor p)
    (hf : Correct p f) (hg : Correct p g) : f = g := by
  funext q
  rcases q.property with ⟨x, hx⟩
  have hq : reachedProjection p x = q := by
    apply Subtype.ext
    exact hx
  calc
    f q = f (reachedProjection p x) := (congrArg f hq).symm
    _ = p.target x := hf x
    _ = g (reachedProjection p x) := (hg x).symm
    _ = g q := congrArg g hq

end ResourceAccessibility.Semantic
