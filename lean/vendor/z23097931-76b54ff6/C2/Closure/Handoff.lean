import C2.Closure.Execution

/-! C2-T7 proof-facing handoff. Literal table and commissioning data are checked
in `StoredCertificate`; JSON parsing remains a reproducibility boundary, while
the complete same-task gate conjunction is represented below. -/
namespace C2.Closure
open C1 C1.FiniteLaw
noncomputable section

structure Export (t : C2.Receipt.Task) where
  packet : C2.Receipt.Packet
  binding : C2.Receipt.Bound t packet
  selectedPath : SupportedWord t.config t.rho t.initial t.inputs
  initialized : C2.Control.kernel (C2.Control.actualSystem t.config t.rho) t.initial.live = true

/-- The record above does not assume the final state is safe or balanced. Those
facts are derived by the constructor and theorem below. -/
def exportTask (t : C2.Receipt.Task) (available : C2.Receipt.Slot → Bool)
    (h : SupportedWord t.config t.rho t.initial t.inputs)
    (hs : C2.Control.kernel (C2.Control.actualSystem t.config t.rho) t.initial.live = true) : Export t :=
  ⟨C2.Receipt.produce t available, C2.Receipt.C2_T5_constructor t available, h, hs⟩

theorem C2_T7_export_binding (t : C2.Receipt.Task) (e : Export t) :
    (C2.Receipt.normalize t e.packet).isSome = true :=
  (C2.Receipt.C2_T5_normalize_iff t e.packet).mpr e.binding

theorem C2_T7_same_packet (t : C2.Receipt.Task) (e : Export t) :
    C2.Control.kernel (C2.Control.actualSystem t.config t.rho) e.packet.finish.live = true ∧
    C2.Resources.stock e.packet.finish.live + e.packet.declaredSpent =
      C2.Resources.stock t.initial.live + e.packet.declaredSupply ∧
    e.packet.journal = t.prior ++ e.packet.events := by
  have runEq := ((C2.Receipt.C2_T5_recorded_iff t e.packet).mp e.binding.1).1
  have safe := C2_T6_native_word_safe t.config t.rho e.selectedPath e.initialized
  change C2.run t.config t.initial t.inputs = (e.packet.finish,e.packet.events) at runEq
  rw [runEq] at safe
  have accounts := C2.Receipt.C2_T5_recorded_accounts t e.packet e.binding.1
  exact ⟨safe,accounts.1,accounts.2⟩

/-- Current receipt support is not proof of a stronger external proposition. -/
inductive ExternalObligation where
 | occurrence | sourceAuthentication | continuingSupply | physicalClock
 | selfProducedSupport | constituentRetention | coGrowth | interchange | kernelVerification
 deriving DecidableEq, Repr, Fintype

def externalStatus (_ : ExternalObligation) : Option Bool := none

theorem C2_T7_no_external_promotion (o : ExternalObligation) : externalStatus o = none := rfl

theorem C2_T7_lossless_same_task_readback (t : C2.Receipt.Task) (e : Export t) :
    C2.Receipt.actual t = (e.packet.finish,e.packet.events) :=
  ((C2.Receipt.C2_T5_recorded_iff t e.packet).mp e.binding.1).1

/-! The executable assembler's mandatory conjunction, represented using the
same receipt vocabulary as Projects 1--19.  Target and finite work/supply caps
remain optional grades; none may substitute for the mandatory same-task gates. -/
def requiredSlots : List C2.Receipt.Slot :=
  [.execution,.access,.clock,.delay,.accounting,.localFunding,
   .viability,.selectedSafe,.serviceContract,.law,.sampleSupport,.history]

structure VerifiedExport (t : C2.Receipt.Task) extends Export t where
  required : ∀ k, k ∈ requiredSlots →
    C2.Receipt.Enabled t k ∧ C2.Receipt.Meaning t packet k ∧
      packet.evidence k = some true

def verifyExport (t : C2.Receipt.Task) (e : Export t)
    (required : ∀ k, k ∈ requiredSlots →
      C2.Receipt.Enabled t k ∧ C2.Receipt.Meaning t e.packet k ∧
        e.packet.evidence k = some true) : VerifiedExport t :=
  ⟨e, required⟩

theorem C2_T7_required_gate_sound (t : C2.Receipt.Task) (e : VerifiedExport t)
    (k : C2.Receipt.Slot) (required : k ∈ requiredSlots) :
    C2.Receipt.Meaning t e.packet k := (e.required k required).2.1

theorem C2_T7_required_gate_receipted (t : C2.Receipt.Task) (e : VerifiedExport t)
    (k : C2.Receipt.Slot) (required : k ∈ requiredSlots) :
    C2.Receipt.grade (e.packet.evidence k) = .supported := by
  rw [(e.required k required).2.2]
  rfl

theorem C2_T7_verified_same_packet (t : C2.Receipt.Task) (e : VerifiedExport t) :
    C2.Control.kernel (C2.Control.actualSystem t.config t.rho) e.packet.finish.live = true ∧
    C2.Resources.stock e.packet.finish.live + e.packet.declaredSpent =
      C2.Resources.stock t.initial.live + e.packet.declaredSupply ∧
    e.packet.journal = t.prior ++ e.packet.events ∧
    C2.Receipt.actual t = (e.packet.finish,e.packet.events) := by
  exact ⟨(C2_T7_same_packet t e.toExport).1,
    (C2_T7_same_packet t e.toExport).2.1,
    (C2_T7_same_packet t e.toExport).2.2,
    C2_T7_lossless_same_task_readback t e.toExport⟩

end
end C2.Closure
