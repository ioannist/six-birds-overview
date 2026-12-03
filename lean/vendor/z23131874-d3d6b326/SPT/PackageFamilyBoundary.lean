import SPT.PrototypeEquivalence
import SPT.MutualCompilation
import Mathlib.Logic.Encodable.Pi

namespace SPT

universe u v w t s
variable {Z : Type u} {X : Type v} {Y : Type w}

/-- Label-independent code for the actual partition of a deterministic lens. -/
def lensFiberCode [DecidableEq X] (f : Z → X) : Z → Z → Bool :=
  fun z w => decide (f z = f w)

def fiberCodeMatrix (c : Z → Z → Bool) : Matrix Z Z ℝ :=
  fun z w => if c z w then 1 else 0

def lensFiberMatrix [DecidableEq X] (f : Z → X) : Matrix Z Z ℝ :=
  fun z w => if f z = f w then 1 else 0

theorem lensFiberMatrix_code [DecidableEq X] (f : Z → X) :
    lensFiberMatrix f = fiberCodeMatrix (lensFiberCode f) := by
  ext z w
  simp [lensFiberMatrix,fiberCodeMatrix,lensFiberCode]

/-- A used macro coordinate is exactly a column of the fiber matrix. -/
theorem lensFiberMatrix_mul_at [Fintype Z] [DecidableEq X]
    (f : Z → X) (M : Matrix Y Z ℝ) (a : Y) (z : Z) :
    (M * lensFiberMatrix f) a z = (M * lensMatrix f) a (f z) := rfl

/-- Equality after observation depends only on the actual partition, even
    when the label type has unused labels. No surjectivity is silently inserted. -/
theorem lens_mul_eq_iff_fiberMatrix [Fintype Z] [DecidableEq X]
    (f : Z → X) (M N : Matrix Y Z ℝ) :
    M * lensMatrix f = N * lensMatrix f ↔ M * lensFiberMatrix f = N * lensFiberMatrix f := by
  constructor
  · intro he
    ext a z
    rw [lensFiberMatrix_mul_at,lensFiberMatrix_mul_at,he]
  · intro he
    ext a x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨z,rfl⟩ := hx
      simpa only [lensFiberMatrix_mul_at] using congrArg (fun L : Matrix Y Z ℝ => L a z) he
    · have hzero (K : Matrix Y Z ℝ) : (K * lensMatrix f) a x = 0 := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro z _
        have hn : f z ≠ x := fun h => hx ⟨z,h⟩
        simp [lensMatrix,hn]
      rw [hzero M,hzero N]

/-- Actual empirical equivalence is determined by an integer horizon and the
    finite Boolean partition code; final supported prototypes contribute no
    additional equivalence relations. -/
theorem empirical_law_eq_iff_fiberCode
    [Fintype Z] [Fintype X] [DecidableEq Z] [DecidableEq X]
    (R : Matrix Z Z ℝ) (τ : ℕ) (f : Z → X) (U : Matrix X Z ℝ)
    (hU : Stochastic U) (hs : ∀ x z, f z ≠ x → U x z = 0)
    (p q : Matrix Y Z ℝ) :
    (p * (R ^ τ * lensMatrix f * U) = q * (R ^ τ * lensMatrix f * U)) ↔
      p * (R ^ τ * fiberCodeMatrix (lensFiberCode f)) =
        q * (R ^ τ * fiberCodeMatrix (lensFiberCode f)) := by
  rw [empirical_law_eq_iff_pre_lift R τ f U hU hs p q]
  simpa only [Matrix.mul_assoc,← lensFiberMatrix_code] using
    lens_mul_eq_iff_fiberMatrix f (p * R ^ τ) (q * R ^ τ)

/-- One finite target R and ONE fixed input encoding can reflect only a
    countable family of pairwise distinct source equivalence kernels. The
    encoding may even be nonlinear; macro carriers may vary with the package.
    Stochastic R, package idempotence, and positive horizon are unnecessary for
    this obstruction. All actual prototype support obligations remain visible. -/
theorem reflected_empirical_package_family_countable
    {I : Type t} {V : Type s} [Fintype Z] [DecidableEq Z]
    (X : I → Type v) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (R : Matrix Z Z ℝ) (encode : V → Matrix Unit Z ℝ)
    (K : I → V → V → Prop) (τ : I → ℕ) (f : (i : I) → Z → X i)
    (U : (i : I) → Matrix (X i) Z ℝ) (hU : ∀ i, Stochastic (U i))
    (hs : ∀ i x z, f i z ≠ x → U i x z = 0)
    (hreflect : ∀ i p q, K i p q ↔
      encode p * (R ^ τ i * lensMatrix (f i) * U i) =
        encode q * (R ^ τ i * lensMatrix (f i) * U i))
    (hsep : ∀ i j, (∀ p q, K i p q ↔ K j p q) → i = j) : Countable I := by
  let code : I → ℕ × (Z → Z → Bool) := fun i => (τ i,lensFiberCode (f i))
  have hi : Function.Injective code := by
    intro i j he
    have ht : τ i = τ j := congrArg Prod.fst he
    have hf : lensFiberCode (f i) = lensFiberCode (f j) := congrArg Prod.snd he
    apply hsep i j
    intro p q
    rw [hreflect i p q,hreflect j p q,
      empirical_law_eq_iff_fiberCode R (τ i) (f i) (U i) (hU i) (hs i),
      empirical_law_eq_iff_fiberCode R (τ j) (f j) (U j) (hU j) (hs j),ht,hf]
  exact hi.countable

end SPT
