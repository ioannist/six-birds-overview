import SelfCarried.General.Completion
import BeforeBirds.SelfAudit
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T5.3(a): all available auditors and subjects are recorded. -/
theorem Completion.reachable_available_in_inventory
    (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) (hD : Completion.Reachable Q A B D) :
    ∀ p ∈ D.Av, p.1 ∈ D.S ∧ p.2 ∈ D.S := by
  unfold Completion.Reachable at hD
  induction hD with
  | refl =>
      intro p hp
      simp [Completion.initial] at hp
  | tail hprev hstep ih =>
      cases hstep with
      | positive =>
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨ha, hx⟩ := ih p hp
            exact ⟨Finset.mem_union.mpr (Or.inl ha),
              Finset.mem_union.mpr (Or.inl hx)⟩
          · obtain ⟨_, ha, hx⟩ := Finset.mem_filter.mp hp
            exact ⟨Finset.mem_union.mpr (Or.inl ha),
              Finset.mem_union.mpr (Or.inl hx)⟩
      | accept a x hav hpass =>
          exact ih

/-- D1-T5.3(a): acceptance remains permitted, available, and internal. -/
theorem Completion.reachable_audit_invariants
    (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) (hD : Completion.Reachable Q A B D) :
    D.Ev ⊆ D.Av ∧ D.Av ⊆ A.Aud ∧
      ∀ p ∈ D.Av, p.1 ∈ D.S ∧ p.2 ∈ D.S :=
  ⟨D.accepted_available, D.available_permitted,
    D.reachable_available_in_inventory Q A B hD⟩

/-- D1-T5.3(a): strict ascent prevents an audit of a maximal-level record. -/
theorem Completion.maximal_record_not_discharged
    (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) (hD : Completion.Reachable Q A B D)
    (hasc : A.StrictAscent) (x : C) (hx : x ∈ D.S)
    (htop : A.level x = D.TopLevel) :
    ¬ D.Discharged x := by
  rintro ⟨a, hae⟩
  have hav : (a,x) ∈ D.Av := D.accepted_available hae
  have haS := (D.reachable_available_in_inventory Q A B hD (a,x) hav).1
  have hA : (a,x) ∈ A.Aud := D.available_permitted hav
  have hasc' := hasc a x hA
  have hle : A.level a ≤ D.TopLevel := Finset.le_sup haS
  simp only [Completion.TopLevel] at htop hle
  omega

/-- D1-T5.3(a): a maximal incurred duty remains open. -/
theorem Completion.maximal_duty_open
    (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) (hD : Completion.Reachable Q A B D)
    (hasc : A.StrictAscent) (x : C) (hx : x ∈ D.Du)
    (hS : x ∈ D.S) (htop : A.level x = D.TopLevel) :
    D.OpenDuty x :=
  ⟨hx, D.maximal_record_not_discharged Q A B hD hasc x hS htop⟩

/-- D1-T5.3(b): the exact accepted-audit certificate relation induces
BBR's finite audit tower under strict ascent and lower coverage. -/
def Completion.auditTower {A : AuditData C} (D : Completion A)
    (hasc : A.StrictAscent) (hcov : D.LowerCoverage) :
    BeforeBirds.FiniteAuditTower where
  topLevel := D.TopLevel
  certifiesCompleteInventory := D.Certifies
  certificateInBounds := by
    intro i j hcert
    rcases hcert with ⟨hj, ⟨x, hx, hxi⟩, _⟩
    exact ⟨by simpa [← hxi, Completion.TopLevel] using
      (Finset.le_sup (f := A.level) hx), hj⟩
  strictAscent := by
    intro i j hcert
    rcases hcert with ⟨_, ⟨x, hx, hxi⟩, ⟨a, ha, haj, hall⟩⟩
    have he := hall x hx hxi
    have hav := D.accepted_available he
    have hAud := D.available_permitted hav
    have hlt := hasc a x hAud
    omega
  lowerCoverage := by
    intro i hi
    exact (hcov i hi).2

/-- D1-T5.3(b): BBR-T14's non-finality conclusion for a reachable
completion state with lower coverage. -/
theorem Completion.receipt_non_finality
    (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) (_hD : Completion.Reachable Q A B D)
    (hasc : A.StrictAscent) (hcov : D.LowerCoverage) :
    BeforeBirds.ReceiptNonFinalityConclusion (D.auditTower hasc hcov) C :=
  BeforeBirds.BBR_T14_receipt_non_finality (D.auditTower hasc hcov)

/-- D1-T5.4: accumulating event audits changes only the event component;
the rule-audit component stays empty for an event-only record state. -/
def Run.EventOnlyRecords {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (N : Nat) :
    Set (EventAudit ρ N) × Set (RuleAudit ρ N) := (∅, ∅)

/-- D1-T5.4: an arbitrary set of event audits has an empty, separately
typed rule-audit component. -/
def Run.eventOnlyState {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (N : Nat)
    (events : Set (EventAudit ρ N)) :
    Set (EventAudit ρ N) × Set (RuleAudit ρ N) := (events, ∅)

theorem Run.any_event_set_produces_no_rule_audit
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (events : Set (EventAudit ρ N)) :
    (ρ.eventOnlyState N events).2 = (∅ : Set (RuleAudit ρ N)) := rfl

theorem Run.any_event_set_not_prospectively_certified
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (events : Set (EventAudit ρ N)) (r : R) :
    ¬ ρ.ProspectivelyCertified N (ρ.eventOnlyState N events).2 r := by
  rw [ρ.any_event_set_produces_no_rule_audit N events]
  rintro ⟨_,a,ha,_⟩
  exact ha

def Run.addEventAudit {O : Operational C R} {B : Finset C}
    {E : Contract O} {ρ : Run O B E} {N : Nat}
    (records : Set (EventAudit ρ N) × Set (RuleAudit ρ N))
    (e : EventAudit ρ N) :
    Set (EventAudit ρ N) × Set (RuleAudit ρ N) :=
  (Set.insert e records.1, records.2)

theorem Run.fold_event_audits_preserves_rule_audits
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (events : List (EventAudit ρ N))
    (records : Set (EventAudit ρ N) × Set (RuleAudit ρ N)) :
    (events.foldl Run.addEventAudit records).2 = records.2 := by
  induction events generalizing records with
  | nil => rfl
  | cons e es ih =>
      simp only [List.foldl_cons]
      exact (ih (Run.addEventAudit records e)).trans rfl

theorem Run.event_audits_do_not_produce_rule_audits
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (events : List (EventAudit ρ N)) :
    (events.foldl Run.addEventAudit (ρ.EventOnlyRecords N)).2 = ∅ := by
  simpa [Run.EventOnlyRecords] using
    ρ.fold_event_audits_preserves_rule_audits N events (ρ.EventOnlyRecords N)

/-- Event-only records cannot prospectively certify a rule when the
separate rule-audit component has no entries. -/
theorem Run.event_only_not_prospectively_certified
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (events : List (EventAudit ρ N)) (r : R) :
    ¬ ρ.ProspectivelyCertified N
      (events.foldl Run.addEventAudit (ρ.EventOnlyRecords N)).2 r := by
  rw [ρ.event_audits_do_not_produce_rule_audits N events]
  rintro ⟨_,a,ha,_⟩
  exact ha

end SelfCarried
