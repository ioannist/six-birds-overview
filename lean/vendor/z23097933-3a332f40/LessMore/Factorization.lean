import SixBirdsIII.FiniteMaps

/-!
# LessMore.Factorization

Generic finite-map factorization through the reachable image of a lens.

The key design choice is that the descended map is defined on `ImageOf q`, not
on an arbitrary ambient codomain.  This makes the factor unique without a
surjectivity hypothesis on `q`.
-/

namespace LessMore

open SixBirdsIII

/-- A readout `p` factors through the reachable image of the lens `q`. -/
def FactorsThrough {X Q Y : Type} (q : X → Q) (p : X → Y) : Prop :=
  ∃ pbar : ImageOf q → Y, ∀ x : X, pbar (qImage q x) = p x

/-- A readout is constant on every fiber of the lens. -/
def FiberConstant {X Q Y : Type} (q : X → Q) (p : X → Y) : Prop :=
  ∀ x x' : X, q x = q x' → p x = p x'

/-- A coarsening witness from `q₁` to `q₂`, both on the same carrier. -/
def Coarsens {X Q₁ Q₂ : Type} (q₁ : X → Q₁) (q₂ : X → Q₂) : Prop :=
  ∃ collapse : ImageOf q₁ → ImageOf q₂,
    ∀ x : X, collapse (qImage q₁ x) = qImage q₂ x

/-- Relation-level form of the fine-to-coarse order. -/
def KernelRefines {X Q₁ Q₂ : Type} (q₁ : X → Q₁) (q₂ : X → Q₂) : Prop :=
  ∀ x x' : X, q₁ x = q₁ x' → q₂ x = q₂ x'

/-- Every lens coarsens to itself. -/
theorem coarsens_refl {X Q : Type} (q : X → Q) : Coarsens q q := by
  exact ⟨fun y => y, fun _ => rfl⟩

/-- Coarsenings compose. -/
theorem coarsens_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (q₃ : X → Q₃) :
    Coarsens q₁ q₂ → Coarsens q₂ q₃ → Coarsens q₁ q₃ := by
  rintro ⟨collapse₁₂, h₁₂⟩ ⟨collapse₂₃, h₂₃⟩
  refine ⟨fun y => collapse₂₃ (collapse₁₂ y), ?_⟩
  intro x
  show collapse₂₃ (collapse₁₂ (qImage q₁ x)) = qImage q₃ x
  rw [h₁₂ x, h₂₃ x]

/-- Kernel refinement is reflexive. -/
theorem kernelRefines_refl {X Q : Type} (q : X → Q) : KernelRefines q q := by
  intro _ _ h
  exact h

/-- Kernel refinements compose. -/
theorem kernelRefines_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (q₃ : X → Q₃) :
    KernelRefines q₁ q₂ → KernelRefines q₂ q₃ → KernelRefines q₁ q₃ := by
  intro h₁₂ h₂₃ x x' h
  exact h₂₃ x x' (h₁₂ x x' h)

/-- A factorization is necessarily constant on lens fibers. -/
theorem factorsThrough_implies_fiberConstant {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FactorsThrough q p → FiberConstant q p := by
  rintro ⟨pbar, hpbar⟩ x x' hq
  have hImage : qImage q x = qImage q x' := by
    apply Subtype.ext
    exact hq
  calc
    p x = pbar (qImage q x) := (hpbar x).symm
    _ = pbar (qImage q x') := by rw [hImage]
    _ = p x' := hpbar x'

/-- Fiber constancy constructs a factor on the reachable image. -/
theorem fiberConstant_implies_factorsThrough {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FiberConstant q p → FactorsThrough q p := by
  intro hconstant
  let pbar : ImageOf q → Y :=
    fun y => p (Classical.choose y.property)
  refine ⟨pbar, ?_⟩
  intro x
  unfold pbar
  have hRepresentative :
      q (Classical.choose (qImage q x).property) = q x :=
    Classical.choose_spec (qImage q x).property
  exact hconstant (Classical.choose (qImage q x).property) x hRepresentative

/-- LDML-T1: factorization through the reachable image is exactly fiber constancy. -/
theorem fiberConstant_iff_factorsThrough {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FiberConstant q p ↔ FactorsThrough q p := by
  constructor
  · exact fiberConstant_implies_factorsThrough q p
  · exact factorsThrough_implies_fiberConstant q p

/-- The factor is unique on the reachable image. -/
theorem factor_unique_on_image {X Q Y : Type}
    (q : X → Q) (p : X → Y)
    (pbar pbar' : ImageOf q → Y)
    (hpbar : ∀ x : X, pbar (qImage q x) = p x)
    (hpbar' : ∀ x : X, pbar' (qImage q x) = p x) :
    pbar = pbar' := by
  funext y
  rcases y.property with ⟨x, hx⟩
  have hy : qImage q x = y := by
    apply Subtype.ext
    exact hx
  calc
    pbar y = pbar (qImage q x) := by rw [hy]
    _ = p x := hpbar x
    _ = pbar' (qImage q x) := (hpbar' x).symm
    _ = pbar' y := by rw [hy]

/-- The map-based coarsening order implies inclusion of kernel relations. -/
theorem coarsens_implies_kernelRefines {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    Coarsens q₁ q₂ → KernelRefines q₁ q₂ := by
  rintro ⟨collapse, hcollapse⟩ x x' hq
  have hImage : qImage q₁ x = qImage q₁ x' := by
    apply Subtype.ext
    exact hq
  have hCoarseImage : qImage q₂ x = qImage q₂ x' := by
    calc
      qImage q₂ x = collapse (qImage q₁ x) := (hcollapse x).symm
      _ = collapse (qImage q₁ x') := by rw [hImage]
      _ = qImage q₂ x' := hcollapse x'
  exact congrArg Subtype.val hCoarseImage

/-- Kernel inclusion constructs the unique collapse on reachable classes. -/
theorem kernelRefines_implies_coarsens {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    KernelRefines q₁ q₂ → Coarsens q₁ q₂ := by
  intro hkernel
  let collapse : ImageOf q₁ → ImageOf q₂ :=
    fun y => qImage q₂ (Classical.choose y.property)
  refine ⟨collapse, ?_⟩
  intro x
  apply Subtype.ext
  unfold collapse
  have hRepresentative :
      q₁ (Classical.choose (qImage q₁ x).property) = q₁ x :=
    Classical.choose_spec (qImage q₁ x).property
  exact hkernel (Classical.choose (qImage q₁ x).property) x hRepresentative

/-- The factor-map and relation presentations of coarsening agree. -/
theorem coarsens_iff_kernelRefines {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    Coarsens q₁ q₂ ↔ KernelRefines q₁ q₂ := by
  constructor
  · exact coarsens_implies_kernelRefines q₁ q₂
  · exact kernelRefines_implies_coarsens q₁ q₂

/-- Finite shadow of the pure-processing boundary: factorization composes. -/
theorem factorsThrough_of_coarsens {X Q₁ Q₂ Y : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (p : X → Y)
    (hcoarse : Coarsens q₁ q₂)
    (hp : FactorsThrough q₂ p) :
    FactorsThrough q₁ p := by
  rcases hcoarse with ⟨collapse, hcollapse⟩
  rcases hp with ⟨pbar, hpbar⟩
  refine ⟨fun y => pbar (collapse y), ?_⟩
  intro x
  show pbar (collapse (qImage q₁ x)) = p x
  rw [hcollapse x]
  exact hpbar x

end LessMore
