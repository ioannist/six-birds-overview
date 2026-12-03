import SixBirdsNeedles.AOR.AuditKernel
import SixBirdsNeedles.AOR.WitnessOperations
import SixBirdsNeedles.AOR.ScopedEvidence

/-! The revised kernel lands in the proved fixed-meaning category. Reflection
closes inference with its evidence carrier unchanged; full accounting has the
separate, exact supplied-payload condition. Operational extensions induce real
morphisms and commute with the reflection unit. -/
namespace SixBirdsNeedles.AOR.KernelReflection
open SixBirdsNeedles.AOR
universe u

abbrev scope (T : AuditKernel.Theory.{u}) : ScopedEvidence.Theory.{u} where
  Label := T.Record
  stratum := T.stratum
  meaning := fun r => ∃ s, T.readout r s
  allowed := fun _ => True

def present {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T) : ScopedEvidence.Object (scope T) where
  base := AuditKernel.object S
  label := id
  stratum_eq := fun _ => rfl
  meaning_iff := fun _ => Iff.rfl
  admissible := fun _ => True.intro

/-- Unique extension is inference closure, never arbitrary new witness choice. -/
theorem canonical_reflection {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T)
    (D : ScopedEvidence.Object (scope T)) (hD : EvidenceReflection.IsClosed D.base)
    (f : ScopedEvidence.Hom (present S) D) :
    ∃ g : ScopedEvidence.Hom (ScopedEvidence.reflect (present S)) D,
      ScopedEvidence.comp g (ScopedEvidence.unit (present S)) = f ∧
      ∀ g', ScopedEvidence.comp g' (ScopedEvidence.unit (present S)) = f → g' = g :=
  ScopedEvidence.reflection_universal hD f

theorem accounted_completion_iff {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T) :
    EvidenceAudit.FullyDischarged (ScopedEvidence.reflect (present S)).base.model
      (ScopedEvidence.reflect (present S)).base.ledger ↔ AuditKernel.Accounted S :=
  (AuditKernel.accounted_iff_full_discharge S).symm

/-- Payment never follows solely from having performed inference closure. -/
theorem reflected_payment_iff {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T) (r : T.Record) :
    (ScopedEvidence.reflect (present S)).base.ledger (.discharged r) ↔ AuditKernel.Paid S r :=
  AuditKernel.discharged_iff_paid S r

def extension {T : AuditKernel.Theory.{u}} {S V : AuditKernel.State T}
    (h : WitnessOperations.Extends S V) : ScopedEvidence.Hom (present S) (present V) where
  base := {
    base := EvidenceReflection.modelIdentity (AuditKernel.model T)
    preserves := by
      intro x hx
      cases x with
      | declared r => exact h.1 r hx
      | registered r => cases hx
      | certificate c r => exact ⟨h.2 c hx.1, hx.2⟩
      | discharged r => cases hx }
  label_eq := fun _ => rfl

def operationMap {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T)
    (B : WitnessOperations.Batch T) :
    ScopedEvidence.Hom (present S) (present (WitnessOperations.applyBatch S B)) :=
  extension (WitnessOperations.apply_extends S B)

theorem operation_naturality {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T)
    (B : WitnessOperations.Batch T) :
    ScopedEvidence.comp (ScopedEvidence.map (operationMap S B)) (ScopedEvidence.unit (present S)) =
      ScopedEvidence.comp (ScopedEvidence.unit (present (WitnessOperations.applyBatch S B)))
        (operationMap S B) := ScopedEvidence.unit_natural _

end SixBirdsNeedles.AOR.KernelReflection
