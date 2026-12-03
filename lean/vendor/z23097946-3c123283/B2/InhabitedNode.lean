import B2.Receipt.Checker
import B2.CertificateAtlas

/-! Compact C1 handoff only: initialized operating nodes with declared command
and observation ports, same-bound receipt, and honest residuals. No bridge,
feedback, stochastic wiring, physical occurrence or public credit is inferred. -/
namespace B2.Handoff
open Certificates Birth Receipt

structure Node (σ : Signature) (X : Type) where
  construction : Construction σ X
  context : Context construction
  word : List σ.Command
  budget : Nat
  compiler : SourceRef
  evaluator : SourceRef
  prior : AuditHistory σ construction.coordinates.size
  submission : Submission construction context
  bound : Bound construction context word budget compiler evaluator prior submission
  available : Slot → Bool
  genesis : CheckedTest (Meaning construction context prior submission .genesis)

/-- All state/operation/readout data are projections of the actual compiler
and loader. This definition cannot swap an engine or assume its adequacy. -/
def Node.active {σ X} (N : Node σ X) : Activation.Activated σ := N.construction.active

def Node.rawTask {σ X} (N : Node σ X) := task N.construction N.context

def Node.evidence {σ X} (N : Node σ X) (s : Slot) :
    Evidence (Meaning N.construction N.context N.prior N.submission s) :=
  inspect _ (packetAvailability N.submission N.available s)
    (coordinateTest N.construction N.context N.word N.budget N.compiler N.evaluator
      N.prior N.submission N.bound N.genesis s).decision

def Node.residuals {σ X} (N : Node σ X) : List Slot :=
  slots.filter (fun s => decide ((N.evidence s).status ≠ .supported))

/-- Canonical factory, with the actual computation and independently justified
formation test supplied by T6. The evidence decisions are not success flags. -/
def produce {σ X} (c : Construction σ X) (k : Context c) (w : List σ.Command) (b : Nat)
    (compiler evaluator : SourceRef) (prior : AuditHistory σ c.coordinates.size)
    (formation : FormationTrace (Presentation σ)) (app : Bool) (available : Slot → Bool)
    (genesis : CheckedTest (Meaning c k prior
      (Birth.produce c k w b compiler evaluator prior formation app) .genesis)) : Node σ X where
  construction := c
  context := k
  word := w
  budget := b
  compiler := compiler
  evaluator := evaluator
  prior := prior
  submission := Birth.produce c k w b compiler evaluator prior formation app
  bound := B2_T6_constructor c k w b compiler evaluator prior formation app
  available := available
  genesis := genesis

/-- This specializes to the actual canonical formation trace and computes its
checker from the formation proof; it needs no external test of genesis. -/
def canonical {σ X} (c : Construction σ X) (seed induction : SourceRef)
    (lawStates : List (Fin c.coordinates.size)) (claims : List (Formula σ))
    (bridge : Application.ReadBridge σ c.coordinates.size) (w : List σ.Command) (b : Nat)
    (compiler evaluator : SourceRef) (prior : AuditHistory σ c.coordinates.size)
    (app : Bool) (available : Slot → Bool) : Node σ X :=
  produce c (canonicalContext c seed induction lawStates claims bridge) w b compiler evaluator prior
    (formationTrace c seed induction) app available
    (canonicalGenesisTest c seed induction lawStates claims bridge w b compiler evaluator prior app)

theorem node_inhabited {σ X} (N : Node σ X) : Nonempty (Fin N.active.data.states) :=
  ⟨N.active.initial⟩

theorem node_realization {σ X} (N : Node σ X) : RawRealization N.rawTask :=
  B2_T6_raw_realization N.construction N.context

theorem node_capabilities {σ X} (N : Node σ X) :
    Runtime.Allowed N.active.policy.allRequirements N.active.environment := N.active.allowed

theorem node_storage {σ X} (N : Node σ X) :
    N.active.bytes.length ≤ N.active.environment.storageBytes := N.active.stored

/-- Node validity is still a separately judged nonvacuous proposition. -/
theorem node_validity {σ X} (N : Node σ X) :
    RawValidity N.rawTask ↔ CertificateAtlas.RuntimeValidity N.rawTask :=
  CertificateAtlas.B2_T8_validity_iff N.rawTask (node_realization N)

theorem node_history {σ X} (N : Node σ X) :
    History.AppendOnly N.prior N.submission.history :=
  (B2_T6_same_witness N.construction N.context N.word N.budget N.compiler N.evaluator
    N.prior N.submission N.bound).2.2

/-- The externally visible status has exactly the supplied-packet meaning. -/
theorem node_supported {σ X} (N : Node σ X) (s : Slot) :
    (N.evidence s).status = .supported ↔
      packetAvailability N.submission N.available s = true ∧
      Meaning N.construction N.context N.prior N.submission s :=
  inspect_supported _ _ _

theorem node_missing {σ X} (N : Node σ X) (s : Slot) :
    (N.evidence s).status = .missing ↔ packetAvailability N.submission N.available s = false :=
  inspect_missing _ _ _

theorem node_refuted {σ X} (N : Node σ X) (s : Slot) :
    (N.evidence s).status = .refuted ↔
      packetAvailability N.submission N.available s = true ∧
      ¬ Meaning N.construction N.context N.prior N.submission s :=
  inspect_refuted _ _ _

theorem node_residuals {σ X} (N : Node σ X) (s : Slot) :
    s ∈ N.residuals ↔ s ∈ slots ∧ (N.evidence s).status ≠ .supported := by
  simp [Node.residuals]

/-- Semantic application is a consequence only of supported actual application
for the bound same packet. Initial inhabitation or an empty residual list in an
unrelated packet cannot substitute for this premise. -/
theorem node_application {σ X} (N : Node σ X)
    (h : (N.evidence .application).status = .supported) : RawApplication N.rawTask := by
  have hm := (node_supported N .application).mp h
  exact (B2_T6_same_witness N.construction N.context N.word N.budget N.compiler N.evaluator
    N.prior N.submission N.bound).2.1 hm.2

end B2.Handoff
