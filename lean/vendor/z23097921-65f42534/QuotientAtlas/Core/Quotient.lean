import QuotientAtlas.Core.Factorization

/-!
# QuotientAtlas.Core.Quotient

Kernel quotients are canonically equivalent to reached images.  This is the
quotient-image core of QAT-T0.
-/

namespace QuotientAtlas

open SixBirdsIII

abbrev KernelQuotient {X Q : Type} (q : Lens X Q) :=
  Quotient (kernelSetoid q)

/-- Canonical map from the carrier to its kernel quotient. -/
def kernelQuotientMap {X Q : Type} (q : Lens X Q) : X → KernelQuotient q :=
  fun x => Quotient.mk (kernelSetoid q) x

/-- Compatibility name for the canonical quotient-class map. -/
abbrev kernelClass := @kernelQuotientMap
/-- The canonical kernel quotient map is surjective. -/
theorem kernelQuotientMap_surjective {X Q : Type} (q : Lens X Q) :
    Function.Surjective (kernelQuotientMap q) := by
  intro z
  induction z using Quotient.ind with
  | _ x => exact ⟨x, rfl⟩

/-- Equality of canonical classes is exactly equality under the lens. -/
theorem kernelClass_eq_iff {X Q : Type} (q : Lens X Q) (x y : X) :
    kernelClass q x = kernelClass q y ↔ q x = q y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- Compatibility spelling of quotient-map surjectivity. -/
theorem kernelClass_surjective {X Q : Type} (q : Lens X Q) :
    Function.Surjective (kernelClass q) :=
  kernelQuotientMap_surjective q

/-- Factorization through the canonical kernel quotient. -/
def FactorsThroughKernelQuotient {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) : Prop :=
  ∃ pbar : KernelQuotient q → Y,
    ∀ x : X, pbar (kernelQuotientMap q x) = p x

/-- Fiber constancy is exactly the well-definedness condition for quotient
factorization. -/
theorem factorsThroughKernelQuotient_iff_fiberConstant {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FactorsThroughKernelQuotient q p ↔ FiberConstantOn q p := by
  constructor
  · rintro ⟨pbar, hpbar⟩ x y hq
    have hclasses : kernelQuotientMap q x = kernelQuotientMap q y :=
      Quotient.sound hq
    calc
      p x = pbar (kernelQuotientMap q x) := (hpbar x).symm
      _ = pbar (kernelQuotientMap q y) := by rw [hclasses]
      _ = p y := hpbar y
  · intro hconstant
    let pbar : KernelQuotient q → Y :=
      Quotient.lift p (fun _ _ h => hconstant _ _ h)
    exact ⟨pbar, fun _ => rfl⟩

/-- Reached-image and kernel-quotient factorization are equivalent. -/
theorem factorsThroughKernelQuotient_iff_reachedImage {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FactorsThroughKernelQuotient q p ↔ FactorsThroughImage q p := by
  rw [factorsThroughKernelQuotient_iff_fiberConstant]
  exact factorization_iff_fiber_constancy q p

/-- Compatibility spelling using “reachable image”. -/
theorem factorsThroughKernelQuotient_iff_reachableImage {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FactorsThroughKernelQuotient q p ↔ FactorsThroughImage q p :=
  factorsThroughKernelQuotient_iff_reachedImage q p

/-- The factor through the canonical quotient is unique. -/
theorem quotientFactor_unique {X Q Y : Type}
    (q : Lens X Q) (p : X → Y)
    (pbar pbar' : KernelQuotient q → Y)
    (hpbar : ∀ x : X, pbar (kernelQuotientMap q x) = p x)
    (hpbar' : ∀ x : X, pbar' (kernelQuotientMap q x) = p x) :
    pbar = pbar' := by
  funext z
  rcases kernelQuotientMap_surjective q z with ⟨x, rfl⟩
  calc
    pbar (kernelQuotientMap q x) = p x := hpbar x
    _ = pbar' (kernelQuotientMap q x) := (hpbar' x).symm

/-- A kernel class has a well-defined reached lens value. -/
def quotientToImage {X Q : Type} (q : Lens X Q) :
    KernelQuotient q → ImageOf q :=
  Quotient.lift
    (fun x => qImage q x)
    (fun _ _ h => by
      apply Subtype.ext
      exact h)

@[simp] theorem quotientToImage_mk {X Q : Type} (q : Lens X Q) (x : X) :
    quotientToImage q (kernelQuotientMap q x) = qImage q x := by
  rfl

/-- Choose a representative of a reached value and return its kernel class. -/
noncomputable def imageToQuotient {X Q : Type} (q : Lens X Q) :
    ImageOf q → KernelQuotient q :=
  fun y => Quotient.mk (kernelSetoid q) (Classical.choose y.property)

/-- Reached values survive quotienting and representative choice. -/
theorem quotientToImage_imageToQuotient {X Q : Type} (q : Lens X Q)
    (y : ImageOf q) :
    quotientToImage q (imageToQuotient q y) = y := by
  apply Subtype.ext
  exact Classical.choose_spec y.property

/-- Kernel classes survive representative choice and re-quotienting. -/
theorem imageToQuotient_quotientToImage {X Q : Type} (q : Lens X Q)
    (z : KernelQuotient q) :
    imageToQuotient q (quotientToImage q z) = z := by
  induction z using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show KernelRel q _ x
    exact Classical.choose_spec (qImage q x).property

/-- The kernel quotient and the reached image are canonically equivalent. -/
noncomputable def kernelQuotientEquivImage {X Q : Type} (q : Lens X Q) :
    KernelQuotient q ≃ ImageOf q where
  toFun := quotientToImage q
  invFun := imageToQuotient q
  left_inv := imageToQuotient_quotientToImage q
  right_inv := quotientToImage_imageToQuotient q

/-- Canonical quotient map of an arbitrary setoid. -/
def canonicalQuotientMap {X : Type} (R : Setoid X) : X → Quotient R :=
  fun x => Quotient.mk R x

/-- The canonical quotient map has exactly the original equivalence as kernel. -/
theorem canonicalQuotientMap_eq_iff {X : Type} (R : Setoid X) (x y : X) :
    canonicalQuotientMap R x = canonicalQuotientMap R y ↔ R.r x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- QAT-T0 package: factorization and quotient-image presentations agree. -/
theorem QAT_T0_kernel_quotient_normal_form {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    (FiberConstantOn q p ↔ FactorsThroughImage q p) ∧
      (FactorsThroughKernelQuotient q p ↔ FactorsThroughImage q p) ∧
      Function.LeftInverse (imageToQuotient q) (quotientToImage q) ∧
      Function.RightInverse (imageToQuotient q) (quotientToImage q) := by
  exact ⟨factorization_iff_fiber_constancy q p,
    factorsThroughKernelQuotient_iff_reachedImage q p,
    imageToQuotient_quotientToImage q,
    quotientToImage_imageToQuotient q⟩

/-- Factorization-only public face of QAT-T0. -/
theorem QAT_T0_factorization_normal_form {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FiberConstantOn q p ↔
      FactorsThroughImage q p ∧ FactorsThroughKernelQuotient q p := by
  constructor
  · intro h
    exact ⟨(factorization_iff_fiber_constancy q p).1 h,
      (factorsThroughKernelQuotient_iff_fiberConstant q p).2 h⟩
  · rintro ⟨h, _⟩
    exact (factorization_iff_fiber_constancy q p).2 h

end QuotientAtlas
