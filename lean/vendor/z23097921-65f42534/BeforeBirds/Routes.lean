import BeforeBirds.HistoricalReceipt
import BeforeBirds.Prices

/-!
# Proof-carrying finite purchase routes and Pareto minima

A route step contains an actual Phase-2 verified purchase receipt.  Route
prices are accumulated componentwise.  The finite Pareto theorem is stated for
a generic finite list so it can also grade future route implementations.
-/
namespace BeforeBirds

/-- Existential wrapper around a verified receipt.  The earlier package,
later package, item, and proof-bearing record remain available as fields. -/
structure VerifiedRouteStep
    (Item Lost Added Freed Residual : Type) where
  source : TheoryPackage Item
  target : TheoryPackage Item
  item : Item
  certificate :
    VerifiedPurchaseReceipt source target item Lost Added Freed Residual

namespace VerifiedRouteStep

def sourcePackageId
    (step : VerifiedRouteStep Item Lost Added Freed Residual) : PackageId :=
  step.source.packageId

def targetPackageId
    (step : VerifiedRouteStep Item Lost Added Freed Residual) : PackageId :=
  step.target.packageId

def price
    (step : VerifiedRouteStep Item Lost Added Freed Residual) : PriceProfile :=
  step.certificate.receipt.price

def sourceIds
    (step : VerifiedRouteStep Item Lost Added Freed Residual) : List SourceId :=
  step.certificate.receipt.sources.map SourceEntry.sourceId

def residualIds
    (step : VerifiedRouteStep Item Lost Added Freed Residual) : List ResidualId :=
  step.certificate.receipt.historicalResiduals.map ResidualEntry.residualId

end VerifiedRouteStep

/-- Endpoint coherence for a finite list of verified steps. -/
inductive RouteChain
    (Item Lost Added Freed Residual : Type) :
    PackageId → PackageId →
      List (VerifiedRouteStep Item Lost Added Freed Residual) → Prop where
  | nil (packageId : PackageId) : RouteChain Item Lost Added Freed Residual packageId packageId []
  | cons {start middle finish : PackageId}
      {tail : List (VerifiedRouteStep Item Lost Added Freed Residual)}
      (head : VerifiedRouteStep Item Lost Added Freed Residual)
      (sourceMatches : head.sourcePackageId = start)
      (targetMatches : head.targetPackageId = middle)
      (rest : RouteChain Item Lost Added Freed Residual middle finish tail) :
      RouteChain Item Lost Added Freed Residual start finish (head :: tail)

/-- A nonempty, item-consistent, endpoint-coherent route of verified purchase
steps under one declared regime. -/
structure PurchaseRoute
    (Item Lost Added Freed Residual : Type) where
  routeId : Nat
  regimeId : Nat
  item : Item
  sourcePackageId : PackageId
  targetPackageId : PackageId
  steps : List (VerifiedRouteStep Item Lost Added Freed Residual)
  nonempty : steps ≠ []
  itemConsistent : ∀ step, step ∈ steps → step.item = item
  chain : RouteChain Item Lost Added Freed Residual sourcePackageId targetPackageId steps

namespace PurchaseRoute

def stepPriceSum :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → PriceProfile
  | [] => PriceProfile.zero
  | step :: rest => PriceProfile.add step.price (stepPriceSum rest)

def totalPrice
    (route : PurchaseRoute Item Lost Added Freed Residual) : PriceProfile :=
  stepPriceSum route.steps

def routeLength
    (route : PurchaseRoute Item Lost Added Freed Residual) : Nat :=
  route.steps.length

def sourceTrail :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → List SourceId
  | [] => []
  | step :: rest => step.sourceIds ++ sourceTrail rest

def residualTrail :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → List ResidualId
  | [] => []
  | step :: rest => step.residualIds ++ residualTrail rest

/-- The source- and route-indexed finite view of historical price used from
Phase 3 onward. -/
structure HistoricalPriceView
    (route : PurchaseRoute Item Lost Added Freed Residual) where
  routeId : Nat := route.routeId
  accumulated : PriceProfile := route.totalPrice
  sources : List SourceId := sourceTrail route.steps
  residuals : List ResidualId := residualTrail route.steps
  length : Nat := route.routeLength

/-- One verified purchase is a one-step lawful route. -/
def single
    (routeId regimeId : Nat)
    (step : VerifiedRouteStep Item Lost Added Freed Residual) :
    PurchaseRoute Item Lost Added Freed Residual where
  routeId := routeId
  regimeId := regimeId
  item := step.item
  sourcePackageId := step.sourcePackageId
  targetPackageId := step.targetPackageId
  steps := [step]
  nonempty := by simp
  itemConsistent := by
    intro candidate hCandidate
    simp at hCandidate
    subst candidate
    rfl
  chain := RouteChain.cons step rfl rfl (RouteChain.nil step.targetPackageId)

@[simp] theorem totalPrice_single
    (routeId regimeId : Nat)
    (step : VerifiedRouteStep Item Lost Added Freed Residual) :
    totalPrice (single routeId regimeId step) = step.price := by
  simp [totalPrice, single, stepPriceSum, PriceProfile.add_zero]

theorem stepPriceSum_append
    (left right : List (VerifiedRouteStep Item Lost Added Freed Residual)) :
    stepPriceSum (left ++ right) =
      PriceProfile.add (stepPriceSum left) (stepPriceSum right) := by
  induction left with
  | nil => simp [stepPriceSum, PriceProfile.zero_add]
  | cons head tail ih =>
      simp [stepPriceSum, ih, PriceProfile.add_assoc]

end PurchaseRoute

/-- A route is Pareto-minimal in a declared finite family when it occurs in the
family and no family member strictly dominates its price. -/
structure ParetoMinimalIn {Route : Type}
    (price : Route → PriceProfile) (routes : List Route) (route : Route) : Prop where
  mem : route ∈ routes
  undominated :
    ∀ candidate, candidate ∈ routes →
      ¬ PriceProfile.StrictlyDominates (price candidate) (price route)

/-- Every nonempty finite route family has a Pareto-minimal member. -/
theorem exists_paretoMinimal_of_nonempty {Route : Type}
    (price : Route → PriceProfile) :
    ∀ routes : List Route, routes ≠ [] →
      ∃ route, ParetoMinimalIn price routes route := by
  intro routes
  induction routes with
  | nil =>
      intro hNonempty
      exact False.elim (hNonempty rfl)
  | cons head tail ih =>
      intro hNonempty
      by_cases hTail : tail = []
      · subst tail
        refine ⟨head, ?_⟩
        refine ⟨by simp, ?_⟩
        intro candidate hCandidate
        simp at hCandidate
        subst candidate
        exact PriceProfile.strictlyDominates_irrefl (price head)
      · rcases ih hTail with ⟨minimal, hMinimal⟩
        by_cases hHead :
            PriceProfile.StrictlyDominates (price head) (price minimal)
        · refine ⟨head, ?_⟩
          refine ⟨by simp, ?_⟩
          intro candidate hCandidate hCandidateHead
          have hCases : candidate = head ∨ candidate ∈ tail := by
            simpa using hCandidate
          rcases hCases with hEq | hTailMem
          · subst candidate
            exact PriceProfile.strictlyDominates_irrefl (price head) hCandidateHead
          · have hCandidateMinimal :
                PriceProfile.StrictlyDominates (price candidate) (price minimal) :=
              PriceProfile.strictlyDominates_trans hCandidateHead hHead
            exact hMinimal.undominated candidate hTailMem hCandidateMinimal
        · refine ⟨minimal, ?_⟩
          refine ⟨by simp [hMinimal.mem], ?_⟩
          intro candidate hCandidate hCandidateMinimal
          have hCases : candidate = head ∨ candidate ∈ tail := by
            simpa using hCandidate
          rcases hCases with hEq | hTailMem
          · subst candidate
            exact hHead hCandidateMinimal
          · exact hMinimal.undominated candidate hTailMem hCandidateMinimal

/-- Distinct minimal alternatives never strictly dominate one another.  This
is the finite antichain statement used by BBR-T5. -/
theorem pareto_minima_form_antichain {Route : Type}
    (price : Route → PriceProfile) (routes : List Route)
    {first second : Route}
    (hFirst : ParetoMinimalIn price routes first)
    (hSecond : ParetoMinimalIn price routes second) :
    ¬ PriceProfile.StrictlyDominates (price first) (price second) :=
  hSecond.undominated first hFirst.mem

/-- Two Pareto-minimal routes with distinct price vectors are incomparable.
Equal-price routes may remain different genealogical routes, so price inequality
is an explicit hypothesis. -/
theorem pareto_minima_incomparable_of_ne_price {Route : Type}
    (price : Route → PriceProfile) (routes : List Route)
    {first second : Route}
    (hFirst : ParetoMinimalIn price routes first)
    (hSecond : ParetoMinimalIn price routes second)
    (hPrice : price first ≠ price second) :
    PriceProfile.Incomparable (price first) (price second) := by
  constructor
  · intro hDominates
    exact hSecond.undominated first hFirst.mem ⟨hDominates, hPrice⟩
  · intro hDominates
    have hNe : price second ≠ price first := fun h => hPrice h.symm
    exact hFirst.undominated second hSecond.mem ⟨hDominates, hNe⟩

/-- BBR-T5, existence half. -/
theorem BBR_T5_finite_route_family_has_minimal {Route : Type}
    (price : Route → PriceProfile) (routes : List Route)
    (hNonempty : routes ≠ []) :
    ∃ route, ParetoMinimalIn price routes route :=
  exists_paretoMinimal_of_nonempty price routes hNonempty

/-- BBR-T5, antichain half. -/
theorem BBR_T5_minimal_routes_form_antichain {Route : Type}
    (price : Route → PriceProfile) (routes : List Route)
    {first second : Route}
    (hFirst : ParetoMinimalIn price routes first)
    (hSecond : ParetoMinimalIn price routes second) :
    ¬ PriceProfile.StrictlyDominates (price first) (price second) :=
  pareto_minima_form_antichain price routes hFirst hSecond

/-- BBR-T5, incomparable-price half. -/
theorem BBR_T5_distinct_minimal_prices_incomparable {Route : Type}
    (price : Route → PriceProfile) (routes : List Route)
    {first second : Route}
    (hFirst : ParetoMinimalIn price routes first)
    (hSecond : ParetoMinimalIn price routes second)
    (hPrice : price first ≠ price second) :
    PriceProfile.Incomparable (price first) (price second) :=
  pareto_minima_incomparable_of_ne_price price routes hFirst hSecond hPrice

end BeforeBirds
