import ToleranceDescent.Reached

namespace ToleranceDescent
variable {X Q R : Type}

/-- Pointwise serving condition. No reflexivity or symmetry is needed yet. -/
def Serves (P : FiniteCenterPackage X Q R) (rho : R → R → Prop)
    (c : Reached P.q) (v : R) : Prop :=
  ∀ x, reachedMap P.q x = c → rho v (P.h x)

def CommonCenter (P : FiniteCenterPackage X Q R) (rho : R → R → Prop)
    (c : Reached P.q) (v : R) : Prop := Allowed P c v ∧ Serves P rho c v

def CatalogNonempty (P : FiniteCenterPackage X Q R) (c : Reached P.q) : Prop :=
  ∃ v, Allowed P c v

def HasCommonCenter (P : FiniteCenterPackage X Q R) (rho : R → R → Prop)
    (c : Reached P.q) : Prop := ∃ v, CommonCenter P rho c v

theorem commonCenter_iff_fiberOutput (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (c : Reached P.q) (v : R) :
    CommonCenter P rho c v ↔
      Allowed P c v ∧ ∀ y, FiberOutput P c y → rho v y := by
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨ha, ?_⟩
    rintro y ⟨x, hx, hxy⟩
    subst y
    exact hs x hx
  · rintro ⟨ha, hs⟩
    exact ⟨ha, fun x hx => hs (P.h x) ⟨x, hx, rfl⟩⟩

/-- Finite decidability is derived from source coverage, not postulated. -/
instance servesDecidable (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (c : Reached P.q) (v : R) : Decidable (Serves P rho c v) :=
  enumeratedForallDecidable P.source
    (fun x => reachedMap P.q x = c → rho v (P.h x))

instance hasCommonCenterDecidable (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (c : Reached P.q) : Decidable (HasCommonCenter P rho c) :=
  listedExistsDecidable (Serves P rho c) (P.centers c)

/-- An explicit finite center search, with no preselected representative. -/
def selectCommonCenter (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (c : Reached P.q) (hex : HasCommonCenter P rho c) :
    {v : R // CommonCenter P rho c v} :=
  selectListed (Serves P rho c) (P.centers c) hex

/-- Catalog feasibility alone is a weaker problem than tolerance feasibility. -/
def selectAllowedCenter (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) (hex : CatalogNonempty P c) :
    {v : R // Allowed P c v} := by
  have h : ∃ v, v ∈ P.centers c ∧ True := by
    rcases hex with ⟨v, hv⟩
    exact ⟨v, hv, True.intro⟩
  let v := selectListed (fun _ : R => True) (P.centers c) h
  exact ⟨v.val, v.property.1⟩

/-- Every rejected listed center has a concrete source counterexample. -/
def rejectedCenterWitness (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (c : Reached P.q) (v : R) (bad : ¬ Serves P rho c v) :
    {x : X // reachedMap P.q x = c ∧ ¬ rho v (P.h x)} :=
  match searchList (fun x => reachedMap P.q x = c ∧ ¬ rho v (P.h x))
      P.source.elements with
  | .found x _ hx => ⟨x, hx⟩
  | .absent hn => False.elim (bad (by
      intro x hx
      by_cases hgood : rho v (P.h x)
      · exact hgood
      · exact False.elim (hn x (P.source.complete x) ⟨hx, hgood⟩)))

/-- Three semantic outcomes. Infeasibility names a reached fiber and rejects
EVERY listed center; no conclusion is packed into an assumed constructor field. -/
inductive FeasibilityDecision (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) : Type where
  | emptySource (empty : X → False)
  | feasible (inhabited : Nonempty X) (centers : Reached P.q → R)
      (valid : ∀ c, CommonCenter P rho c (centers c))
  | infeasible (fiber : Reached P.q)
      (rejects : ∀ v, Allowed P fiber v → ¬ Serves P rho fiber v)

/-- Computed three-way feasibility decision. Duplicate reached-cover visits
only repeat a test; they never create a center obligation at an unreached label. -/
def decideCenterFeasibility (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho] :
    FeasibilityDecision P rho :=
  match hs : P.source.elements with
  | [] => .emptySource (by
      intro x
      have hm := P.source.complete x
      rw [hs] at hm
      cases hm)
  | x :: xs =>
      match searchList (fun c => ¬ HasCommonCenter P rho c) (reachedCover P) with
      | .found c _ hn => .infeasible c (by
          intro v hv hp
          exact hn ⟨v, hv, hp⟩)
      | .absent hall =>
          have hc : ∀ c, HasCommonCenter P rho c := by
            intro c
            by_cases h : HasCommonCenter P rho c
            · exact h
            · exact False.elim (hall c (reachedCover_complete P c) h)
          .feasible ⟨x⟩
            (fun c => (selectCommonCenter P rho c (hc c)).val)
            (fun c => (selectCommonCenter P rho c (hc c)).property)

def CatalogFeasibilityDecision (P : FiniteCenterPackage X Q R) : Type :=
  FeasibilityDecision P (fun _ _ => True)

/-- Actual catalog feasibility computation, even before rho is supplied. -/
def decideCatalogFeasibility (P : FiniteCenterPackage X Q R) [DecidableEq Q] :
    CatalogFeasibilityDecision P :=
  decideCenterFeasibility P (fun _ _ => True)

theorem catalog_choices_iff_nonempty (P : FiniteCenterPackage X Q R) :
    (∃ phi : Reached P.q → R, ∀ c, Allowed P c (phi c)) ↔
    ∀ c, CatalogNonempty P c := by
  constructor
  · rintro ⟨phi, hp⟩ c
    exact ⟨phi c, hp c⟩
  · intro hc
    exact ⟨fun c => (selectAllowedCenter P c (hc c)).val,
      fun c => (selectAllowedCenter P c (hc c)).property⟩

/-- Phase-1 TDR-T0 semantic normal form. The executable decisions above provide
witnesses without adding an ambient inhabitant or a center-selection axiom. -/
theorem TDR_T0_reached_center_package_normal_form (P : FiniteCenterPackage X Q R) :
    (∀ c : Reached P.q, ∃ x, reachedMap P.q x = c) ∧
    ((∃ phi : Reached P.q → R, ∀ c, Allowed P c (phi c)) ↔
      ∀ c, CatalogNonempty P c) :=
  ⟨reached_surjective P.q, catalog_choices_iff_nonempty P⟩

end ToleranceDescent
