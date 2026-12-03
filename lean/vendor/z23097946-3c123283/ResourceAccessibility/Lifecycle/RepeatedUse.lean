import ResourceAccessibility.Composition.Costs

namespace ResourceAccessibility.Lifecycle

/-- Lifecycle fields remain separate even when a downstream policy later forms
one operational total. Historical and marginal prices are not silently added to
that total. -/
structure LifecycleCostSplit where
  acquisition : ResourceProfile
  setup : ResourceProfile
  storage : ResourceProfile
  verification : ResourceProfile
  onlinePerUse : ResourceProfile
  maintenancePerUse : ResourceProfile
  marginalExtension : ResourceProfile
  historicalPurchase : ResourceProfile

namespace LifecycleCostSplit

/-- Current enablement/setup burden before repeated executions. -/
def fixedOperational (cost : LifecycleCostSplit) : ResourceProfile :=
  ResourceProfile.add cost.acquisition
    (ResourceProfile.add cost.setup
      (ResourceProfile.add cost.storage cost.verification))

/-- One use includes online execution plus its declared maintenance burden. -/
def perUseOperational (cost : LifecycleCostSplit) : ResourceProfile :=
  ResourceProfile.add cost.onlinePerUse cost.maintenancePerUse

/-- Current operational cost for `uses` executions. Historical purchase and
marginal extension remain separately named fields. -/
def operationalTotal (cost : LifecycleCostSplit) (uses : Nat) : ResourceProfile :=
  ResourceProfile.add cost.fixedOperational
    (ResourceProfile.scale uses cost.perUseOperational)

end LifecycleCostSplit

/-- A finite repeated-use lifecycle. -/
structure RepeatedUseLifecycle where
  costs : LifecycleCostSplit
  uses : Nat

namespace RepeatedUseLifecycle

def total (life : RepeatedUseLifecycle) : ResourceProfile :=
  life.costs.operationalTotal life.uses

end RepeatedUseLifecycle

/-- Scalar projection used only for exact break-even statements under one
explicit scalar policy. -/
structure ScalarLifecycle where
  fixed : Nat
  perUse : Nat
  deriving Repr, DecidableEq, BEq

namespace ScalarLifecycle

def total (cost : ScalarLifecycle) (uses : Nat) : Nat :=
  cost.fixed + uses * cost.perUse

end ScalarLifecycle

/-- Proof-bearing first crossover between two scalar lifecycle policies. -/
structure BreakEvenCertificate (direct compiled : ScalarLifecycle) where
  firstUse : Nat
  atBreakEven : compiled.total firstUse ≤ direct.total firstUse
  before : ∀ n, n < firstUse → direct.total n < compiled.total n
  after : ∀ n, firstUse ≤ n → compiled.total n ≤ direct.total n

/-- The certificate identifies the first use count at which compilation is no
more expensive and proves that the ordering stays reversed afterwards. -/
theorem BreakEvenCertificate.first_is_exact
    {direct compiled : ScalarLifecycle}
    (certificate : BreakEvenCertificate direct compiled) :
    compiled.total certificate.firstUse ≤ direct.total certificate.firstUse ∧
    ∀ n, n < certificate.firstUse →
      ¬ (compiled.total n ≤ direct.total n) := by
  constructor
  · exact certificate.atBreakEven
  · intro n hn hle
    exact (Nat.not_lt_of_ge hle) (certificate.before n hn)

end ResourceAccessibility.Lifecycle
