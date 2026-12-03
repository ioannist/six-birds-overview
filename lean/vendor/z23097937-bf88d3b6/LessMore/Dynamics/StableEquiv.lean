import LessMore.Descent

/-!
# LessMore.Dynamics.StableEquiv

The least equivalence relation containing a declared relation and stable under
an endomap.  This is the abstract Lean kernel for LDML-T7.  The finite runner
computes the same object by iterating `Eq(theta ∪ F[theta])` until a plateau.
-/

namespace LessMore.Dynamics

/-- Relation inclusion. -/
def RelContains {X : Type} (r s : X → X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, r x y → s x y

/-- Stability of a relation under an endomap. -/
def FStable {X : Type} (F : X → X) (r : X → X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, r x y → r (F x) (F y)

/-- The equivalence relation freely generated from `theta` while closing under
forward application of `F`. -/
inductive StableClosureRel {X : Type} (F : X → X) (theta : X → X → Prop) :
    X → X → Prop where
  | base {x y : X} : theta x y → StableClosureRel F theta x y
  | refl (x : X) : StableClosureRel F theta x x
  | symm {x y : X} :
      StableClosureRel F theta x y → StableClosureRel F theta y x
  | trans {x y z : X} :
      StableClosureRel F theta x y →
      StableClosureRel F theta y z →
      StableClosureRel F theta x z
  | step {x y : X} :
      StableClosureRel F theta x y → StableClosureRel F theta (F x) (F y)

/-- The generated relation contains the initial relation. -/
theorem stableClosure_contains {X : Type} (F : X → X) (theta : X → X → Prop) :
    RelContains theta (StableClosureRel F theta) := by
  intro x y h
  exact StableClosureRel.base h

/-- The generated relation is an equivalence relation. -/
theorem stableClosure_equivalence {X : Type} (F : X → X)
    (theta : X → X → Prop) :
    Equivalence (StableClosureRel F theta) :=
  ⟨StableClosureRel.refl,
    fun h => StableClosureRel.symm h,
    fun hxy hyz => StableClosureRel.trans hxy hyz⟩

/-- The generated relation is stable under the endomap. -/
theorem stableClosure_stable {X : Type} (F : X → X)
    (theta : X → X → Prop) :
    FStable F (StableClosureRel F theta) := by
  intro x y h
  exact StableClosureRel.step h

/-- Universal minimality: every stable equivalence containing `theta` also
contains the generated stable closure. -/
theorem stableClosure_minimal {X : Type} (F : X → X)
    (theta rho : X → X → Prop)
    (hrho : Equivalence rho)
    (hcontains : RelContains theta rho)
    (hstable : FStable F rho) :
    RelContains (StableClosureRel F theta) rho := by
  intro x y h
  induction h with
  | base htheta => exact hcontains htheta
  | refl x => exact hrho.refl x
  | symm h ih => exact hrho.symm ih
  | trans hxy hyz ihxy ihyz => exact hrho.trans ihxy ihyz
  | step h ih => exact hstable ih

/-- Monotonicity of stable closure in its initial relation. -/
theorem stableClosure_monotone {X : Type} (F : X → X)
    (theta phi : X → X → Prop)
    (hsub : RelContains theta phi) :
    RelContains (StableClosureRel F theta) (StableClosureRel F phi) := by
  exact stableClosure_minimal F theta (StableClosureRel F phi)
    (stableClosure_equivalence F phi)
    (by intro _ _ h; exact StableClosureRel.base (hsub h))
    (stableClosure_stable F phi)

/-- A relation that is already an `F`-stable equivalence is a fixed point of
stable closure. -/
theorem stableClosure_fixed {X : Type} (F : X → X)
    (theta : X → X → Prop)
    (hequiv : Equivalence theta)
    (hstable : FStable F theta) :
    ∀ x y : X, StableClosureRel F theta x y ↔ theta x y := by
  intro x y
  constructor
  · intro h
    exact stableClosure_minimal F theta theta hequiv (by intro _ _ h; exact h) hstable h
  · intro h
    exact StableClosureRel.base h

/-- Stable closure is idempotent. -/
theorem stableClosure_idempotent {X : Type} (F : X → X)
    (theta : X → X → Prop) :
    ∀ x y : X,
      StableClosureRel F (StableClosureRel F theta) x y ↔
      StableClosureRel F theta x y := by
  exact stableClosure_fixed F (StableClosureRel F theta)
    (stableClosure_equivalence F theta)
    (stableClosure_stable F theta)

/-- An explicit unstable pair becomes a genuinely new identification in the
stable closure. -/
theorem stableClosure_strict_of_witness {X : Type} (F : X → X)
    (theta : X → X → Prop) {x y : X}
    (hxy : theta x y) (himage : ¬ theta (F x) (F y)) :
    StableClosureRel F theta (F x) (F y) ∧ ¬ theta (F x) (F y) := by
  exact ⟨StableClosureRel.step (StableClosureRel.base hxy), himage⟩

/-- The quotient by the least stable relation. -/
def StableQuotient {X : Type} (F : X → X) (theta : X → X → Prop) : Type :=
  Quot (StableClosureRel F theta)

/-- Canonical quotient map into the least stable quotient. -/
def stableClass {X : Type} (F : X → X) (theta : X → X → Prop) :
    X → StableQuotient F theta :=
  Quot.mk (StableClosureRel F theta)

/-- The old relation maps canonically into the stable quotient. -/
def stableCollapse {X : Type} (F : X → X) (theta : X → X → Prop) :
    Quot theta → StableQuotient F theta :=
  Quot.lift (stableClass F theta)
    (fun _ _ h => Quot.sound (StableClosureRel.base h))

/-- The collapse commutes with the two quotient maps. -/
theorem stableCollapse_commutes {X : Type} (F : X → X)
    (theta : X → X → Prop) (x : X) :
    stableCollapse F theta (Quot.mk theta x) = stableClass F theta x := by
  rfl

/-- Exact dynamics induced on the stable quotient. -/
def stableDynamics {X : Type} (F : X → X) (theta : X → X → Prop) :
    StableQuotient F theta → StableQuotient F theta :=
  Quot.lift (fun x => stableClass F theta (F x))
    (fun _ _ h => Quot.sound (StableClosureRel.step h))

/-- The induced dynamics commutes exactly with the stable quotient map. -/
theorem stableDynamics_commutes {X : Type} (F : X → X)
    (theta : X → X → Prop) (x : X) :
    stableDynamics F theta (stableClass F theta x) = stableClass F theta (F x) := by
  rfl

/-- Lawhood form: the endomap descends through its least stable quotient. -/
theorem stableQuotient_lawful {X : Type} (F : X → X)
    (theta : X → X → Prop) :
    LessMore.LawDescends (stableClass F theta) F (stableClass F theta) := by
  refine ⟨fun y => stableDynamics F theta y.val, ?_⟩
  intro x
  rfl

/-- LDML-T7 in one conjunction: containment, stability, universal minimality,
and exact quotient dynamics. -/
theorem least_stable_coarsening {X : Type} (F : X → X)
    (theta : X → X → Prop) :
    RelContains theta (StableClosureRel F theta) ∧
      FStable F (StableClosureRel F theta) ∧
      (∀ rho : X → X → Prop,
        Equivalence rho → RelContains theta rho → FStable F rho →
        RelContains (StableClosureRel F theta) rho) ∧
      LessMore.LawDescends (stableClass F theta) F (stableClass F theta) := by
  exact ⟨stableClosure_contains F theta,
    stableClosure_stable F theta,
    fun rho heq hcontains hstable =>
      stableClosure_minimal F theta rho heq hcontains hstable,
    stableQuotient_lawful F theta⟩

end LessMore.Dynamics
