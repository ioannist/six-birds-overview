import AccessRank.Cover

namespace AccessRank

universe u v w z

/-- D2-D6: a candidate whole is a rational space with a cone of linear
restrictions to the local pieces of a declared cover. -/
structure CandidateWhole {P : Type u} [PartialOrder P] {I : Type v}
    [LinearOrder I] [Fintype I] {V : P → Type w}
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]
    (S : StatePresheaf V) (C : FiniteCover P I)
    (W : Type z) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] where
  project : ∀ i, W →ₗ[ℚ] V (C.piece i)
  cone : ∀ e : C.PairIndex,
    (S.res (C.overlap_left e)).comp (project e.1.1) =
      (S.res (C.overlap_right e)).comp (project e.1.2)

namespace CandidateWhole

variable {P : Type u} [PartialOrder P] {I : Type v}
    [LinearOrder I] [Fintype I] {V : P → Type w}
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]
    {W : Type z} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    {S : StatePresheaf V} {C : FiniteCover P I}

/-- D2-D6: the linear reconstruction map from a candidate whole into the
space of compatible local families. -/
def reconstruction (B : CandidateWhole S C W) : W →ₗ[ℚ] C.H0 S where
  toFun x := ⟨fun i => B.project i x, by
    change C.delta0 S (fun i => B.project i x) = 0
    funext e
    have h := congrArg (fun f : W →ₗ[ℚ] V (C.overlap e) => f x) (B.cone e)
    exact sub_eq_zero.mpr h⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    simp
  map_smul' c x := by
    apply Subtype.ext
    funext i
    simp

/-- D2-D6: separation is injectivity of reconstruction. -/
def Separated (B : CandidateWhole S C W) : Prop :=
  Function.Injective B.reconstruction

/-- D2-D6: gluing-completeness is surjectivity of reconstruction. -/
def GluingComplete (B : CandidateWhole S C W) : Prop :=
  Function.Surjective B.reconstruction

/-- D2-D6: states invisible to every local projection. -/
abbrev InvisiblePart (B : CandidateWhole S C W) := B.reconstruction.ker

/-- D2-D6: compatible families absent from the declared candidate whole. -/
abbrev GluingDefect (B : CandidateWhole S C W) : Type _ :=
  C.H0 S ⧸ B.reconstruction.range

end CandidateWhole

end AccessRank
