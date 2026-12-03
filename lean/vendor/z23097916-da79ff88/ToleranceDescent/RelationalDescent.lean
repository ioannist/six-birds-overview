import ToleranceDescent.Centers

namespace ToleranceDescent
variable {X Q R : Type}

/-- A whole admissible factor. The relation is oriented center-to-output. -/
structure ApproximateFactor (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) where
  value : Reached P.q → R
  allowed : ∀ c, Allowed P c (value c)
  respects : ∀ x, rho (value (reachedMap P.q x)) (P.h x)

def PairwiseCompatible (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) : Prop :=
  ∀ x y, P.q x = P.q y → rho (P.h x) (P.h y)

/-- Chronological relation composition; symmetry is NOT built in. -/
def RelationComposition {A B C : Type} (r : A → B → Prop)
    (s : B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b, r a b ∧ s b c

/-- Each reached fiber has at least one output that is an allowed center. -/
def AdmissibleOutputRepresentative (P : FiniteCenterPackage X Q R) : Prop :=
  ∀ c, ∃ x, reachedMap P.q x = c ∧ Allowed P c (P.h x)

def AllOutputsAllowed (P : FiniteCenterPackage X Q R) : Prop :=
  ∀ x, Allowed P (reachedMap P.q x) (P.h x)

theorem allOutputsAllowed_gives_representative (P : FiniteCenterPackage X Q R)
    (ha : AllOutputsAllowed P) : AdmissibleOutputRepresentative P := by
  intro c
  rcases reached_surjective P.q c with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  rw [← hx]
  exact ha x

theorem factor_gives_common_center (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (f : ApproximateFactor P rho) (c : Reached P.q) :
    CommonCenter P rho c (f.value c) := by
  refine ⟨f.allowed c, ?_⟩
  intro x hx
  rw [← hx]
  exact f.respects x

/-- The factor is constructed by finite searches over the declared catalogs. -/
def constructApproximateFactor (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (hc : ∀ c, HasCommonCenter P rho c) : ApproximateFactor P rho where
  value := fun c => (selectCommonCenter P rho c (hc c)).val
  allowed := fun c => (selectCommonCenter P rho c (hc c)).property.1
  respects := fun x =>
    (selectCommonCenter P rho (reachedMap P.q x) (hc _)).property.2 x rfl

/-- Exact common-neighborhood criterion; no symmetry or triangle is used here. -/
theorem TDR_T1_common_center_iff (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho] :
    Nonempty (ApproximateFactor P rho) ↔ ∀ c, HasCommonCenter P rho c := by
  constructor
  · rintro ⟨f⟩ c
    exact ⟨f.value c, factor_gives_common_center P rho f c⟩
  · intro hc
    exact ⟨constructApproximateFactor P rho hc⟩

/-- One rejecting reached fiber rules out every whole admissible factor. -/
theorem rejecting_fiber_blocks_every_factor (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (c : Reached P.q)
    (hn : ∀ v, Allowed P c v → ¬ Serves P rho c v) :
    ¬ Nonempty (ApproximateFactor P rho) := by
  rintro ⟨f⟩
  exact hn (f.value c) (f.allowed c) (factor_gives_common_center P rho f c).2

/-- Pairwise compatibility is sufficient only with an allowed representative. -/
theorem pairwise_supplies_centers (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (hp : PairwiseCompatible P rho)
    (hr : AdmissibleOutputRepresentative P) :
    ∀ c, HasCommonCenter P rho c := by
  intro c
  rcases hr c with ⟨x, hx, ha⟩
  refine ⟨P.h x, ha, ?_⟩
  intro y hy
  apply hp x y
  exact (reachedMap_eq_iff P.q x y).1 (hx.trans hy.symm)

theorem TDR_T1_pairwise_sufficient (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho]
    (hp : PairwiseCompatible P rho) (hr : AdmissibleOutputRepresentative P) :
    Nonempty (ApproximateFactor P rho) :=
  ⟨constructApproximateFactor P rho (pairwise_supplies_centers P rho hp hr)⟩

/-- Only the SAME symmetric relation is used on both sides of this square. -/
theorem TDR_T1_squared_necessary (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (symm : ∀ a b, rho a b → rho b a)
    (f : ApproximateFactor P rho) :
    PairwiseCompatible P (RelationComposition rho rho) := by
  intro x y hxy
  have hc := (reachedMap_eq_iff P.q x y).2 hxy
  refine ⟨f.value (reachedMap P.q x), symm _ _ (f.respects x), ?_⟩
  rw [hc]
  exact f.respects y

/-- Squaring a tolerance is still reflexive and symmetric, not necessarily
transitive. Composition of two DIFFERENT tolerances is deliberately untyped. -/
def squaredTolerance (rho : Tolerance R) : Tolerance R where
  r := RelationComposition rho.r rho.r
  refl := fun a => ⟨a, rho.refl a, rho.refl a⟩
  symm := by
    rintro a b ⟨v, hav, hvb⟩
    exact ⟨v, rho.symm hvb, rho.symm hav⟩

/-- The Phase-1 implication pair, with its admissibility and symmetry gates. -/
theorem TDR_T1_relational_boundary (P : FiniteCenterPackage X Q R)
    (rho : Tolerance R) [DecidableEq Q] [DecidableRel rho.r]
    (hr : AdmissibleOutputRepresentative P) :
    (PairwiseCompatible P rho.r → Nonempty (ApproximateFactor P rho.r)) ∧
    (Nonempty (ApproximateFactor P rho.r) →
      PairwiseCompatible P (RelationComposition rho.r rho.r)) := by
  constructor
  · exact fun hp => TDR_T1_pairwise_sufficient P rho.r hp hr
  · rintro ⟨f⟩
    exact TDR_T1_squared_necessary P rho.r (fun _ _ h => rho.symm h) f

/-- Empty sources admit a unique empty factor without a target default value. -/
def emptyApproximateFactor (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (empty : X → False) : ApproximateFactor P rho where
  value := emptyReachedFactor P.q empty
  allowed := fun c => False.elim (emptyReachedElim P.q empty c)
  respects := fun x => False.elim (empty x)

/-- Factor equality is equality of its value map; the remaining fields are proofs. -/
theorem approximateFactor_ext (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (f g : ApproximateFactor P rho)
    (he : f.value = g.value) : f = g := by
  cases f with
  | mk fv fa fr =>
    cases g with
    | mk gv ga gr =>
      dsimp at he
      cases he
      rfl

theorem emptyApproximateFactor_unique (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (empty : X → False)
    (f g : ApproximateFactor P rho) : f = g :=
  approximateFactor_ext P rho f g
    (emptyReachedFactor_unique P.q empty f.value g.value)

/-- A decision gives exactly its advertised semantic outcome. -/
def FeasibilityDecision.Sound {P : FiniteCenterPackage X Q R}
    {rho : R → R → Prop} : FeasibilityDecision P rho → Prop
  | .emptySource _ => Nonempty (ApproximateFactor P rho)
  | .feasible _ _ _ => Nonempty (ApproximateFactor P rho)
  | .infeasible _ _ => ¬ Nonempty (ApproximateFactor P rho)

theorem feasibilityDecision_sound (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) (d : FeasibilityDecision P rho) : d.Sound := by
  cases d with
  | emptySource h => exact ⟨emptyApproximateFactor P rho h⟩
  | feasible _ phi hp =>
    exact ⟨⟨phi, fun c => (hp c).1,
      fun x => (hp (reachedMap P.q x)).2 x rfl⟩⟩
  | infeasible c hn => exact rejecting_fiber_blocks_every_factor P rho c hn

theorem TDR_T0_computed_decision_sound (P : FiniteCenterPackage X Q R)
    (rho : R → R → Prop) [DecidableEq Q] [DecidableRel rho] :
    (decideCenterFeasibility P rho).Sound :=
  feasibilityDecision_sound P rho (decideCenterFeasibility P rho)

end ToleranceDescent
