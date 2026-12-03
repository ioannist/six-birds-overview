import LadderCompose.ProductBound

namespace LadderCompose.Toys.ProductSharp

abbrev Z3 := Fin 3
abbrev X2 := Fin 2

/-- Fine partition `{0,1}|{2}`. -/
def fineMap : Z3 → X2 := fun z => if z = 2 then 1 else 0

/-- Identity top lens. -/
def topMap : X2 → X2 := fun x => x

def fineLens : ReachedLens Z3 X2 where
  map := fineMap
  reached := by native_decide

def topLens : ReachedLens X2 X2 where
  map := topMap
  reached := by native_decide

def tower : ReachedTower Z3 X2 X2 := ⟨fineLens, topLens⟩

/-- Every incoming row arrives at microstate `0`. -/
def A : Kernel Z3 Z3 := fun _ z => if z = 0 then 1 else 0

def Astoch : StochasticKernel Z3 Z3 where
  val := A
  nonnegative := by native_decide
  row_mass_one := by native_decide

/-- The fine prototype has weights `(1/3,2/3,0)` in the first block. -/
def UfKernel : Kernel X2 Z3 := fun x z =>
  if x = 0 then
    if z = 0 then (1 : Rat) / 3
    else if z = 1 then (2 : Rat) / 3
    else 0
  else if z = 2 then 1 else 0

def UfStoch : StochasticKernel X2 Z3 where
  val := UfKernel
  nonnegative := by native_decide
  row_mass_one := by native_decide

def Uf : BlockLift Z3 X2 fineLens where
  kernel := UfStoch
  supported := by native_decide
  «section» := by native_decide

/-- Downstream rows `0 -> δ0`, `1 -> (2/5)δ0+(3/5)δ2`, `2 -> δ2`. -/
def B : Kernel Z3 Z3 := fun z w =>
  if z = 0 then
    if w = 0 then 1 else 0
  else if z = 1 then
    if w = 0 then (2 : Rat) / 5
    else if w = 2 then (3 : Rat) / 5
    else 0
  else if w = 2 then 1 else 0

def Bstoch : StochasticKernel Z3 Z3 where
  val := B
  nonnegative := by native_decide
  row_mass_one := by native_decide

abbrev error : Kernel Z3 Z3 := tower.prototypeErrorKernel Astoch Uf
abbrev topReadout : Kernel Z3 X2 := tower.relativeReadout Bstoch
abbrev difference : Kernel Z3 X2 := tower.routeDifference Astoch Bstoch Uf

/-- The incoming prototype error is exactly `(-2/3,2/3,0)`. -/
theorem LCM_07_error_value :
    ∀ z, error z = fun w =>
      if w = 0 then -(2 : Rat) / 3
      else if w = 1 then (2 : Rat) / 3
      else 0 := by
  native_decide

/-- Every error row is fine-block balanced. -/
theorem LCM_07_block_balance : ∀ z, BlockBalanced fineLens (error z) := by
  exact tower.prototypeError_blockBalanced Astoch Uf

/-- Exact prototype-misfit value. -/
theorem LCM_07_PM : ∀ z, tv (error z) = (2 : Rat) / 3 := by
  native_decide

/-- Stable exact-PM compatibility name. -/
theorem LCM_07_exact_PM : ∀ z, tv (error z) = (2 : Rat) / 3 :=
  LCM_07_PM

/-- Exact top-relative pair diameter. -/
theorem LCM_07_relative_L :
    tower.RelativeLumpabilityBound Bstoch ((3 : Rat) / 5) := by
  unfold ReachedTower.RelativeLumpabilityBound FiberDiameterBound
  native_decide

/-- Stable exact-relative-L compatibility name. -/
theorem LCM_07_exact_relative_L :
    tower.RelativeLumpabilityBound Bstoch ((3 : Rat) / 5) :=
  LCM_07_relative_L

/-- The exact restricted coefficient is certified by the unit-TV same-fiber
Dirac difference `δ₁-δ₀`, which attains the value `3/5`. -/
def LCM_07_restrictedCoefficientCertificate :
    ExactRestrictedCoefficient fineLens topReadout ((3 : Rat) / 5) where
  pairUpper := LCM_07_relative_L
  witness := subRow (dirac (1 : Z3)) (dirac (0 : Z3))
  witnessBalanced := by
    unfold BlockBalanced
    native_decide
  witnessUnitTV := by native_decide
  witnessAttains := by native_decide

/-- Exact ordinary fine pair diameter; here it agrees with the relative one. -/
theorem LCM_07_ordinary_L :
    tower.OrdinaryLumpabilityBound Bstoch ((3 : Rat) / 5) := by
  unfold ReachedTower.OrdinaryLumpabilityBound FiberDiameterBound
  native_decide

/-- Stable exact block-balance compatibility name. -/
theorem LCM_07_exact_block_balance : ∀ z, BlockBalanced fineLens (error z) :=
  LCM_07_block_balance

/-- The staged-minus-direct route difference is exactly `(-2/5,2/5)`. -/
theorem LCM_07_difference_value :
    ∀ z, difference z = fun y =>
      if y = 0 then -(2 : Rat) / 5 else (2 : Rat) / 5 := by
  native_decide

/-- Exact route mismatch row value. -/
theorem LCM_07_RM : ∀ z, tv (difference z) = (2 : Rat) / 5 := by
  native_decide

/-- Stable exact-RM compatibility name. -/
theorem LCM_07_exact_RM : ∀ z, tv (difference z) = (2 : Rat) / 5 :=
  LCM_07_RM

/-- The product is attained exactly: `(2/3)(3/5)=2/5`. -/
theorem LCM_07_product_equality :
    ((2 : Rat) / 3) * ((3 : Rat) / 5) = (2 : Rat) / 5 := by
  native_decide

/-- One-term transport decomposition of every prototype-error row. -/
def sharpTerm : FiberDifferenceTerm fineLens where
  weight := (2 : Rat) / 3
  weight_nonnegative := by native_decide
  left := 1
  right := 0
  sameFiber := by native_decide

/-- Exact proof-carrying transport for each incoming row. -/
def errorTransport : tower.PrototypeErrorTransport Astoch Uf :=
  have h1 : ∀ z, sumFiberTerms [sharpTerm] = tower.prototypeErrorKernel Astoch Uf z := by
    native_decide
  have h2 : ∀ z, fiberWeightSum [sharpTerm] = tv (tower.prototypeErrorKernel Astoch Uf z) := by
    native_decide
  fun z => { terms := [sharpTerm], reconstruct := h1 z, weight_exact := h2 z }

/-- The general relational product theorem specializes to this exact case. -/
theorem LCM_07_general_product_bound :
    tower.RouteMismatchBound Astoch Bstoch Uf
      (((2 : Rat) / 3) * ((3 : Rat) / 5)) := by
  apply tower.routeMismatchBound_le_prototypeMisfit_mul_relativeL
    Astoch Bstoch Uf ((2 : Rat) / 3) ((3 : Rat) / 5)
  · native_decide
  · intro z
    exact le_of_eq (LCM_07_PM z)
  · exact LCM_07_relative_L
  · exact errorTransport

/-- LCM-07 is an exact equality witness, so no universal coefficient smaller
than one can replace the constant in the product law. -/
theorem LCM_07_sharp_constant_one :
    ∀ z, tv (difference z) = ((2 : Rat) / 3) * ((3 : Rat) / 5) := by
  intro z
  rw [LCM_07_RM z, LCM_07_product_equality]

/-- Display theorem used by the frozen Phase-3 release contract. -/
theorem LCM_07_sharp_product_family_display :
    (∀ z, tv (error z) = (2 : Rat) / 3) ∧
    tower.RelativeLumpabilityBound Bstoch ((3 : Rat) / 5) ∧
    (∀ z, tv (difference z) = ((2 : Rat) / 3) * ((3 : Rat) / 5)) :=
  ⟨LCM_07_PM, LCM_07_relative_L, LCM_07_sharp_constant_one⟩

end LadderCompose.Toys.ProductSharp
