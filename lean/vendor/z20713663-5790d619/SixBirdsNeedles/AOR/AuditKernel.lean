import SixBirdsNeedles.AOR.EvidenceReflection
import Mathlib.Logic.Equiv.Basic

/-! Public kernel of revised AOR. Records persist after payment. Status-indexed
payloads prove exactly their declared readouts. Canonical closure registers
reachable obligations and supplied evidence; it never manufactures a payload.
Consumer delivery requires an explicit acceptance policy for its target. -/
namespace SixBirdsNeedles.AOR.AuditKernel
open SixBirdsNeedles.AOR
open EvidenceAudit RuleClosure
universe u

structure Theory where
  Record : Type u
  stratum : Record → DefectStrata.StratumName
  Status : Record → Type u
  Payload : (r : Record) → Status r → Type u
  readout : (r : Record) → Status r → Prop
  payload_sound : ∀ r s, Payload r s → readout r s
  depends : Record → Record → Prop

abbrev Certificate (T : Theory.{u}) := (r : T.Record) × (s : T.Status r) × T.Payload r s

structure State (T : Theory.{u}) where
  demanded : T.Record → Prop
  supplied : Certificate T → Prop

/-- Reachability registers all dependencies, regardless of whether their
status readouts have already been paid. -/
inductive Reach {T : Theory.{u}} (S : State T) : T.Record → Prop where
  | root {r} : S.demanded r → Reach S r
  | step {r d} : Reach S r → T.depends r d → Reach S d

theorem reach_without_dependencies {T : Theory.{u}} (S : State T)
    (hn : ∀ a b, ¬ T.depends a b) (r : T.Record) : Reach S r ↔ S.demanded r := by
  constructor
  · intro h
    cases h with
    | root hr => exact hr
    | step hr hd => exact False.elim (hn _ _ hd)
  · exact Reach.root

def Persistent {T : Theory.{u}} (S : State T) := { r : T.Record // Reach S r }

def Paid {T : Theory.{u}} (S : State T) (r : T.Record) : Prop :=
  ∃ s : T.Status r, ∃ p : T.Payload r s, S.supplied ⟨r, s, p⟩

def Unpaid {T : Theory.{u}} (S : State T) := { r : T.Record // Reach S r ∧ ¬ Paid S r }
def Accounted {T : Theory.{u}} (S : State T) : Prop := ∀ r, Reach S r → Paid S r

abbrev model (T : Theory.{u}) : AuditModel.{u} where
  Obligation := T.Record
  Evidence := Certificate T
  stratum := T.stratum
  meaning := fun r => ∃ s, T.readout r s
  valid := fun c r => c.1 = r
  valid_sound := by
    rintro ⟨r, s, p⟩ a h
    cases h
    exact ⟨s, T.payload_sound r s p⟩
  depends := T.depends

def seed {T : Theory.{u}} (S : State T) : Fact (model T) → Prop
  | .declared r => S.demanded r
  | .certificate c r => S.supplied c ∧ c.1 = r
  | _ => False

theorem seed_sound {T : Theory.{u}} (S : State T) : Below (seed S) (Interpreted (model T)) := by
  intro x hx
  cases x with
  | declared r => trivial
  | registered r => cases hx
  | certificate c r => exact hx.2
  | discharged r => cases hx

def ledger {T : Theory.{u}} (S : State T) := completion (rules (model T)) (seed S)

def object {T : Theory.{u}} (S : State T) : EvidenceReflection.Object.{u} :=
  ⟨model T, seed S, seed_sound S⟩

def declarationInvariant {T : Theory.{u}} (S : State T) : Fact (model T) → Prop
  | .declared r => Reach S r
  | _ => True

theorem declared_iff {T : Theory.{u}} (S : State T) (r : T.Record) :
    ledger S (.declared r) ↔ Reach S r := by
  constructor
  · apply completion_le (rules (model T)) (T := declarationInvariant S)
    · intro x hx
      cases x with
      | declared a => exact .root hx
      | registered a => trivial
      | certificate c a => trivial
      | discharged a => trivial
    · intro rule h
      cases rule with
      | register a => trivial
      | verify c a => trivial
      | account a => trivial
      | dependency a b hd => exact .step (h (.declared a) (by simp [rules])) hd
  · intro h
    induction h with
    | root hr => exact seed_le_completion _ _ _ hr
    | @step a b h hd ih =>
      apply completion_closed (rules (model T)) (seed S) (.dependency a b hd)
      intro x hx
      have he : x = .declared a := by simpa [rules] using hx
      subst x
      exact ih

/-- Inference closure cannot add an unsupplied witness. -/
theorem discharged_iff_paid {T : Theory.{u}} (S : State T) (r : T.Record) :
    ledger S (.discharged r) ↔ Paid S r := by
  rw [ledger, discharge_iff_evidence]
  constructor
  · rintro (h | ⟨⟨a, s, p⟩, hs, he⟩)
    · cases h
    · cases he; exact ⟨s, p, hs⟩
  · rintro ⟨s, p, hp⟩
    exact Or.inr ⟨⟨r, s, p⟩, hp, rfl⟩

theorem accounted_iff_full_discharge {T : Theory.{u}} (S : State T) :
    Accounted S ↔ FullyDischarged (model T) (ledger S) := by
  constructor
  · intro h r hr
    exact (discharged_iff_paid S r).mpr (h r ((declared_iff S r).mp hr))
  · intro h r hr
    exact (discharged_iff_paid S r).mp (h r ((declared_iff S r).mpr hr))

theorem accounted_iff_no_unpaid {T : Theory.{u}} (S : State T) :
    Accounted S ↔ ∀ _r : Unpaid S, False := by
  constructor
  · intro h r; exact r.2.2 (h r.1 r.2.1)
  · intro h r hr
    exact Classical.byContradiction (fun hn => h ⟨r, hr, hn⟩)

/-- Only the unpaid-defect carrier is emptied. Its persistent record remains. -/
theorem paid_record_persists {T : Theory.{u}} (S : State T) (r : T.Record)
    (hr : Reach S r) (hp : Paid S r) :
    (∃ p : Persistent S, p.1 = r) ∧ ¬ ∃ p : Unpaid S, p.1 = r := by
  refine ⟨⟨⟨r, hr⟩, rfl⟩, ?_⟩
  rintro ⟨p, he⟩
  exact p.2.2 (he.symm ▸ hp)

def StratumAccounted {T : Theory.{u}} (S : State T) (s : DefectStrata.StratumName) : Prop :=
  ∀ r, T.stratum r = s → Reach S r → Paid S r

/-- The unpaid records in one stratum. -/
def StratumUnpaid {T : Theory.{u}} (S : State T)
    (s : DefectStrata.StratumName) :=
  { r : Unpaid S // T.stratum r.1 = s }

/-- Every unpaid record belongs to exactly one tagged stratum. -/
def unpaidEquivStrata {T : Theory.{u}} (S : State T) :
    Equiv (Unpaid S) (Sigma (StratumUnpaid S)) where
  toFun r := ⟨T.stratum r.1, r, rfl⟩
  invFun r := r.2.1
  left_inv := by intro r; rfl
  right_inv := by
    rintro ⟨s, r, hs⟩
    cases hs
    rfl

theorem stratumAccounted_iff_no_unpaid {T : Theory.{u}}
    (S : State T) (s : DefectStrata.StratumName) :
    StratumAccounted S s ↔ ∀ _r : StratumUnpaid S s, False := by
  constructor
  · intro h r
    exact r.1.2.2 (h r.1.1 r.2 r.1.2.1)
  · intro h r hs hr
    exact Classical.byContradiction (fun hn =>
      h ⟨⟨r, hr, hn⟩, hs⟩)

theorem accounted_iff_all_strata {T : Theory.{u}} (S : State T) :
    Accounted S ↔ ∀ s, StratumAccounted S s := by
  exact ⟨fun h _ r _ hr => h r hr, fun h r hr => h (T.stratum r) r rfl hr⟩

/-- This readout is existential over statuses, not a proof of every possible
application goal for the record. A consumer must use the policy below. -/
theorem paid_readout {T : Theory.{u}} (S : State T) (r : T.Record) (h : Paid S r) :
    ∃ s, T.readout r s := by
  obtain ⟨s, p, _⟩ := h
  exact ⟨s, T.payload_sound r s p⟩

structure Policy (T : Theory.{u}) (Target : T.Record → Prop) where
  accepts : (r : T.Record) → T.Status r → Prop
  sound : ∀ r s, accepts r s → T.readout r s → Target r

def Delivered {T : Theory.{u}} {Target : T.Record → Prop} (P : Policy T Target)
    (S : State T) (r : T.Record) : Prop :=
  Reach S r ∧ ∃ s : T.Status r, ∃ p : T.Payload r s,
    S.supplied ⟨r, s, p⟩ ∧ P.accepts r s

theorem delivery_sound {T : Theory.{u}} {Target : T.Record → Prop} (P : Policy T Target)
    (S : State T) (r : T.Record) (h : Delivered P S r) : Target r := by
  obtain ⟨_, s, p, _, ha⟩ := h
  exact P.sound r s ha (T.payload_sound r s p)

/-- The canonical mathematical closure theorem requires no witness selector. -/
theorem canonical_closure {T : Theory.{u}} (S : State T) :
    Closed (rules (model T)) (ledger S) ∧ Below (seed S) (ledger S) ∧
    ∀ L, Below (seed S) L → Closed (rules (model T)) L → Below (ledger S) L :=
  ⟨completion_closed _ _, seed_le_completion _ _, fun _ h hc => completion_le _ h hc⟩

theorem closure_preserves_meaning {T : Theory.{u}} (S : State T) :
    Below (ledger S) (Interpreted (model T)) := completion_semantic_sound _ _ (seed_sound S)

end SixBirdsNeedles.AOR.AuditKernel
