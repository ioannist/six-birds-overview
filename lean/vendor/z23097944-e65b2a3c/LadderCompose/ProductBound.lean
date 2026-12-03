import LadderCompose.RelativeLumpability

namespace LadderCompose

universe u v w

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Relational maximum-row bound on the incoming prototype error. -/
def PrototypeMisfitBound
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p : Rat) : Prop :=
  RowTVBound (T.prototypeErrorKernel A Uf) p

/-- Proof-carrying decompositions for all prototype-error rows. The finite
mathematical construction matches positive and negative mass inside each fine
fiber. -/
def PrototypeErrorTransport
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Type _ :=
  ∀ z, FiberTransportDecomposition T.fine ((T.prototypeErrorKernel A Uf) z)

/-- Generic finite transport completeness supplies each prototype-error row
decomposition from the already proved block-balance equation. -/
noncomputable def prototypeErrorTransport_of_complete
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hcomplete : TransportComplete T.fine) :
    T.PrototypeErrorTransport A Uf := by
  intro z
  exact Classical.choice (hcomplete _ (T.prototypeError_blockBalanced A Uf z))

/-- The zero-diameter endpoint of the product law needs no transport
certificate: balanced prototype errors are annihilated by a fiber-constant
downstream readout. -/
theorem routeMismatchBound_zero_of_relativeDiameter_zero
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hL : T.RelativeLumpabilityBound B 0) :
    T.RouteMismatchBound A B Uf 0 := by
  have hop := blockBalancedOperatorBound_zero_of_zeroDiameter
    T.fine (T.relativeReadout B) hL
  intro z
  rw [routeDifference_eq_prototypeError_action]
  simpa [relativeReadout, kernelComp, mul_zero] using
    (hop ((T.prototypeErrorKernel A Uf) z)
      (T.prototypeError_blockBalanced A Uf z))

/-- The relative product law in relational maximum-row form. -/
theorem routeMismatchBound_le_prototypeMisfit_mul_relativeL
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ell : Rat)
    (hell : 0 ≤ ell)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hL : T.RelativeLumpabilityBound B ell)
    (htransport : T.PrototypeErrorTransport A Uf) :
    T.RouteMismatchBound A B Uf (p * ell) := by
  intro z
  have hop := fiberDiameter_implies_transportRestricted
    T.fine (T.relativeReadout B) ell hell hL
      ((T.prototypeErrorKernel A Uf) z) (htransport z)
  have hpmz : tv ((T.prototypeErrorKernel A Uf) z) ≤ p := hPM z
  have hmul : tv ((T.prototypeErrorKernel A Uf) z) * ell ≤ p * ell :=
    mul_le_mul_of_nonneg_right hpmz hell
  rw [routeDifference_eq_prototypeError_action] at *
  exact le_trans hop hmul

/-- Stable release name for the top-relative product theorem. -/
theorem routeMismatchBound_of_PM_mul_relativeL
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ell : Rat)
    (hell : 0 ≤ ell)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hL : T.RelativeLumpabilityBound B ell)
    (htransport : T.PrototypeErrorTransport A Uf) :
    T.RouteMismatchBound A B Uf (p * ell) :=
  T.routeMismatchBound_le_prototypeMisfit_mul_relativeL
    A B Uf p ell hell hPM hL htransport

/-- The ordinary fine lumpability coefficient supplies the weaker but often
more familiar product bound. -/
theorem routeMismatchBound_le_prototypeMisfit_mul_ordinaryL
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ell : Rat)
    (hell : 0 ≤ ell)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hL : T.OrdinaryLumpabilityBound B ell)
    (htransport : T.PrototypeErrorTransport A Uf) :
    T.RouteMismatchBound A B Uf (p * ell) :=
  T.routeMismatchBound_le_prototypeMisfit_mul_relativeL
    A B Uf p ell hell hPM (T.relativeLumpability_of_ordinary B ell hL) htransport

/-- DLC-T4: both the sharp top-relative product law and its ordinary-lumpability
corollary. Exact optimality of the constant is witnessed in `Toys.ProductSharp`. -/
theorem DLC_T4_sharp_prototype_lumpability_product_law
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ellRelative ellOrdinary : Rat)
    (hrel0 : 0 ≤ ellRelative)
    (hord0 : 0 ≤ ellOrdinary)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hRelative : T.RelativeLumpabilityBound B ellRelative)
    (hOrdinary : T.OrdinaryLumpabilityBound B ellOrdinary)
    (htransport : T.PrototypeErrorTransport A Uf) :
    T.RouteMismatchBound A B Uf (p * ellRelative) ∧
      T.RouteMismatchBound A B Uf (p * ellOrdinary) :=
  ⟨T.routeMismatchBound_le_prototypeMisfit_mul_relativeL
      A B Uf p ellRelative hrel0 hPM hRelative htransport,
   T.routeMismatchBound_le_prototypeMisfit_mul_ordinaryL
      A B Uf p ellOrdinary hord0 hPM hOrdinary htransport⟩

/-- The sharp product law with the finite transport-completeness boundary
isolated at the lens, rather than a row-by-row product certificate. -/
theorem DLC_T4_sharp_product_law_of_complete
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ellRelative ellOrdinary : Rat)
    (hrel0 : 0 ≤ ellRelative)
    (hord0 : 0 ≤ ellOrdinary)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hRelative : T.RelativeLumpabilityBound B ellRelative)
    (hOrdinary : T.OrdinaryLumpabilityBound B ellOrdinary)
    (hcomplete : TransportComplete T.fine) :
    T.RouteMismatchBound A B Uf (p * ellRelative) ∧
      T.RouteMismatchBound A B Uf (p * ellOrdinary) :=
  T.DLC_T4_sharp_prototype_lumpability_product_law
    A B Uf p ellRelative ellOrdinary hrel0 hord0 hPM hRelative hOrdinary
    (T.prototypeErrorTransport_of_complete A Uf hcomplete)

/-- Q14c for every finite reached tower: the prototype error's transport is
constructed from block balance, and both product bounds use only numerical
misfit and fiber-diameter hypotheses. -/
theorem DLC_T4_sharp_product_law_proved
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ellRelative ellOrdinary : Rat)
    (hrel0 : 0 ≤ ellRelative)
    (hord0 : 0 ≤ ellOrdinary)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hRelative : T.RelativeLumpabilityBound B ellRelative)
    (hOrdinary : T.OrdinaryLumpabilityBound B ellOrdinary) :
    T.RouteMismatchBound A B Uf (p * ellRelative) ∧
      T.RouteMismatchBound A B Uf (p * ellOrdinary) :=
  T.DLC_T4_sharp_product_law_of_complete
    A B Uf p ellRelative ellOrdinary hrel0 hord0 hPM hRelative hOrdinary
    (FiniteFiberTransport.transportComplete T.fine)

/-- Chained numerical form. For relational bounds the order between the
chosen relative and ordinary coefficients is supplied explicitly; it holds
when these are their respective exact same-fiber diameters. -/
theorem DLC_T4_product_chain_proved
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (p ellRelative ellOrdinary : Rat)
    (hp : 0 ≤ p) (hrel0 : 0 ≤ ellRelative)
    (hle : ellRelative ≤ ellOrdinary)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hRelative : T.RelativeLumpabilityBound B ellRelative) :
    T.RouteMismatchBound A B Uf (p * ellRelative) ∧
      p * ellRelative ≤ p * ellOrdinary ∧
      T.RouteMismatchBound A B Uf (p * ellOrdinary) := by
  have hfirst := T.routeMismatchBound_le_prototypeMisfit_mul_relativeL
    A B Uf p ellRelative hrel0 hPM hRelative
    (T.prototypeErrorTransport_of_complete A Uf
      (FiniteFiberTransport.transportComplete T.fine))
  have hmul := mul_le_mul_of_nonneg_left hle hp
  exact ⟨hfirst, hmul, fun z => le_trans (hfirst z) hmul⟩

end ReachedTower

end LadderCompose
