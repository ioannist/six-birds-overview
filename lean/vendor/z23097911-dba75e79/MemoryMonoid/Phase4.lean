import MemoryMonoid.DiagnosticInsufficiency
import MemoryMonoid.EmergentCoherence
import MemoryMonoid.Toys.DiagnosticCollision
import MemoryMonoid.Toys.EmergentCoherence
import MemoryMonoid.Toys.ThreeStateNoGo

namespace MemoryMonoid

/-- MM-T7: equal interface and per-generator diagnostics can coexist with
inequivalent element dynamics and with different generated-monoid classes. -/
theorem MM_T7_diagnostic_insufficiency :
    Toys.swapFixLegacyPanel = Toys.transientLegacyPanel ∧
    Toys.swapFixHeightPeriod.height = 0 ∧
    Toys.swapFixHeightPeriod.period = 2 ∧
    Toys.transientHeightPeriod.height = 2 ∧
    Toys.transientHeightPeriod.period = 1 ∧
    Toys.coherenceCatalogLegacyPanel = Toys.aperiodicCatalogLegacyPanel ∧
    Toys.coherenceGeneratorMarginals = Toys.aperiodicGeneratorMarginals ∧
    HasPeriodicElement Toys.coherenceGeneratedMonoid ∧
    Aperiodic Toys.diagnosticAperiodicMonoid := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Toys.positiveCatalog_hasPeriodic,
    Toys.diagnosticAperiodicMonoid_aperiodic⟩

/-- MM-T8: two period-one idempotent generators produce a period-two local
group on four states.  The exact three-state impossibility is retained as an
independently replayed finite receipt, and the generated group is localized on
a proper image because every primitive generator is globally singular. -/
theorem MM_T8_idempotent_generated_emergent_coherence :
    Transformation.comp Toys.coherenceE Toys.coherenceE = Toys.coherenceE ∧
    Transformation.comp Toys.coherenceF Toys.coherenceF = Toys.coherenceF ∧
    Toys.coherenceEHeightPeriod.period = 1 ∧
    Toys.coherenceFHeightPeriod.period = 1 ∧
    Toys.coherenceCompositeHeightPeriod.period = 2 ∧
    HasNontrivialLocalGroup Toys.coherenceGeneratedMonoid ∧
    Singular Toys.coherenceLocalGroup.unit ∧
    Toys.threeStateIdempotentPairNoGoReceipt.nonAperiodicPairCount = 0 := by
  exact ⟨Toys.coherenceE_idempotent,
    Toys.coherenceF_idempotent,
    rfl, rfl, rfl,
    ⟨Toys.coherenceLocalGroup, Toys.coherenceLocalGroup_nontrivial⟩,
    Toys.coherenceLocalGroup_localized.1,
    rfl⟩

end MemoryMonoid
