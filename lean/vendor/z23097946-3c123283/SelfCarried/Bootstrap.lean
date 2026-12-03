import SelfCarried.Operational

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-D11: level, permitted audit pairs, and an independently declared test. -/
structure AuditData (C : Type) where
  level : C → Nat
  Aud : Finset (C × C)
  Passes : C → C → Prop

/-- D1-D11: strict ascent is a hypothesis on permitted audits. -/
def AuditData.StrictAscent (A : AuditData C) : Prop :=
  ∀ a x, (a, x) ∈ A.Aud → A.level x < A.level a

/-- D1-D11: five-component completion state with acceptance proof in its type. -/
structure Completion (A : AuditData C) where
  S : Finset C
  Av : Finset (C × C)
  Ev : Finset (C × C)
  Du : Finset C
  Rq : Finset C
  available_permitted : Av ⊆ A.Aud
  accepted_available : Ev ⊆ Av
  accepted_passes : ∀ p ∈ Ev, A.Passes p.1 p.2

/-- D1-D11: componentwise inclusion order on completion states. -/
def Completion.Below {A : AuditData C} (D E : Completion A) : Prop :=
  D.S ⊆ E.S ∧ D.Av ⊆ E.Av ∧ D.Ev ⊆ E.Ev ∧
  D.Du ⊆ E.Du ∧ D.Rq ⊆ E.Rq

variable {A : AuditData C}

@[ext] theorem Completion.ext (D E : Completion A)
    (hS : D.S = E.S) (hAv : D.Av = E.Av) (hEv : D.Ev = E.Ev)
    (hDu : D.Du = E.Du) (hRq : D.Rq = E.Rq) : D = E := by
  cases D with
  | mk S Av Ev Du Rq _ _ _ =>
    cases E with
    | mk S' Av' Ev' Du' Rq' _ _ _ =>
      cases hS
      cases hAv
      cases hEv
      cases hDu
      cases hRq
      rfl

/-- D1-D11: the initial completion state has only its seed records. -/
def Completion.initial (A : AuditData C) (B : Finset C) : Completion A where
  S := B
  Av := ∅
  Ev := ∅
  Du := ∅
  Rq := ∅
  available_permitted := by simp
  accepted_available := by simp
  accepted_passes := by simp

/-- D1-D11: available audits whose auditor and subject are recorded. -/
def AuditData.available (A : AuditData C) (S : Finset C) : Finset (C × C) :=
  A.Aud.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

/-- D1-D11: support requirements from declared-enabled rules. -/
def Rules.requirements (Q : Rules C R) (S : Finset C) : Finset C :=
  (Finset.univ.filter fun r => Q.premises r ⊆ S).image Q.realizer

/-- D1-D11: positive completion adds records, duties and requirements, never evidence. -/
def Completion.positive (Q : Rules C R) (A : AuditData C)
    (D : Completion A) : Completion A where
  S := D.S ∪ Q.G D.S
  Av := D.Av ∪ A.available D.S
  Ev := D.Ev
  Du := D.Du ∪ D.S
  Rq := D.Rq ∪ Q.requirements D.S
  available_permitted := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact D.available_permitted h
    · exact (Finset.mem_filter.mp h).1
  accepted_available := by
    intro p hp
    exact Finset.mem_union.mpr (Or.inl (D.accepted_available hp))
  accepted_passes := D.accepted_passes

/-- D1-D11: acceptance requires availability and a proof that the audit passes. -/
def Completion.accept (A : AuditData C) (D : Completion A) (a x : C)
    (hav : (a, x) ∈ D.Av) (hpass : A.Passes a x) : Completion A where
  S := D.S
  Av := D.Av
  Ev := insert (a, x) D.Ev
  Du := D.Du
  Rq := D.Rq
  available_permitted := D.available_permitted
  accepted_available := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · simpa [h] using hav
    · exact D.accepted_available h
  accepted_passes := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · simpa [h] using hpass
    · exact D.accepted_passes p h

/-- D1-D11: a duty is discharged by some accepted audit of that subject. -/
def Completion.Discharged (D : Completion A) (x : C) : Prop :=
  ∃ a, (a, x) ∈ D.Ev

/-- D1-D11: an incurred duty with no accepted auditor is open. -/
def Completion.OpenDuty (D : Completion A) (x : C) : Prop :=
  x ∈ D.Du ∧ ¬ D.Discharged x

/-- D1-D11: a recorded realizer requirement absent from inventory is open. -/
def Completion.OpenRequirement (D : Completion A) (i : C) : Prop :=
  i ∈ D.Rq ∧ i ∉ D.S

/-- D1-T5.3(b): highest level of the recorded inventory. -/
def Completion.TopLevel (D : Completion A) : Nat := D.S.sup A.level

/-- D1-T5.3(b): accepted audits from one inhabited level to a higher one. -/
def Completion.Certifies (D : Completion A) (i j : Nat) : Prop :=
  j ≤ D.TopLevel ∧
  (∃ x ∈ D.S, A.level x = i) ∧
  ∃ a ∈ D.S, A.level a = j ∧
    ∀ x ∈ D.S, A.level x = i → (a, x) ∈ D.Ev

/-- D1-T5.3(b): every level below the top is inhabited and has a certificate. -/
def Completion.LowerCoverage (D : Completion A) : Prop :=
  ∀ i, i < D.TopLevel → (∃ x ∈ D.S, A.level x = i) ∧
    ∃ j, D.Certifies i j

/-- D1-D11: concrete co-presence test in a declared run. -/
def AuditData.CoPresent {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (a x : C) : Prop :=
  ∃ t, a ∈ O.present (ρ.states t) ∧ x ∈ O.present (ρ.states t)

/-- D1-D11: the accepted co-presence record carries its actual evidence round. -/
structure CoPresenceRecord {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) where
  auditor : C
  subject : C
  round : Nat
  auditorPresent : auditor ∈ O.present (ρ.states round)
  subjectPresent : subject ∈ O.present (ρ.states round)

/-- D1-D11: a co-presence acceptance event retains its `(a,x,t)` receipt. -/
structure CoPresenceAcceptance {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (A : AuditData C) where
  before : Completion A
  record : CoPresenceRecord ρ
  available : (record.auditor, record.subject) ∈ before.Av
  coPresenceTest : ∀ a x, A.Passes a x ↔ AuditData.CoPresent ρ a x

/-- The state after a timed co-presence acceptance. -/
def CoPresenceAcceptance.after {O : Operational C R} {B : Finset C} {E : Contract O}
    {ρ : Run O B E} {A : AuditData C} (e : CoPresenceAcceptance ρ A) : Completion A :=
  e.before.accept A e.record.auditor e.record.subject e.available
    ((e.coPresenceTest _ _).2 ⟨e.record.round,
      e.record.auditorPresent, e.record.subjectPresent⟩)

/-- The timed receipt's auditor and subject appear in the accepted pair component. -/
theorem CoPresenceAcceptance.recorded {O : Operational C R} {B : Finset C}
    {E : Contract O} {ρ : Run O B E} {A : AuditData C}
    (e : CoPresenceAcceptance ρ A) :
    (e.record.auditor, e.record.subject) ∈ e.after.Ev := by
  simp [CoPresenceAcceptance.after, Completion.accept]

/-- D1-D11: one completion move is `𝔅` or an acceptance with its proof. -/
inductive Completion.Step (Q : Rules C R) (A : AuditData C) :
    Completion A → Completion A → Prop where
  | positive (D : Completion A) : Completion.Step Q A D (Completion.positive Q A D)
  | accept (D : Completion A) (a x : C) (hav : (a,x) ∈ D.Av)
      (hpass : A.Passes a x) :
      Completion.Step Q A D (D.accept A a x hav hpass)

/-- D1-D11: reachability is the reflexive-transitive closure of completion moves. -/
def Completion.Reachable (Q : Rules C R) (A : AuditData C) (B : Finset C)
    (D : Completion A) : Prop :=
  Relation.ReflTransGen (Completion.Step Q A) (Completion.initial A B) D

theorem Completion.Reachable.initial {Q : Rules C R} {A : AuditData C}
    {B : Finset C} : Completion.Reachable Q A B (Completion.initial A B) :=
  Relation.ReflTransGen.refl

theorem Completion.Reachable.positive {Q : Rules C R} {A : AuditData C}
    {B : Finset C} {D : Completion A} (hD : Completion.Reachable Q A B D) :
    Completion.Reachable Q A B (Completion.positive Q A D) :=
  Relation.ReflTransGen.tail hD (Completion.Step.positive D)

theorem Completion.Reachable.accept {Q : Rules C R} {A : AuditData C}
    {B : Finset C} {D : Completion A} (hD : Completion.Reachable Q A B D)
    (a x : C) (hav : (a,x) ∈ D.Av) (hpass : A.Passes a x) :
    Completion.Reachable Q A B (D.accept A a x hav hpass) :=
  Relation.ReflTransGen.tail hD (Completion.Step.accept D a x hav hpass)

/-- A timed co-presence event is an acceptance step in completion reachability. -/
theorem CoPresenceAcceptance.reachable_after {O : Operational C R} {B : Finset C}
    {E : Contract O} {ρ : Run O B E} {A : AuditData C}
    (e : CoPresenceAcceptance ρ A) (Q : Rules C R) (seed : Finset C)
    (hbefore : Completion.Reachable Q A seed e.before) :
    Completion.Reachable Q A seed e.after := by
  exact Completion.Reachable.accept hbefore e.record.auditor e.record.subject
    e.available ((e.coPresenceTest _ _).2
      ⟨e.record.round, e.record.auditorPresent, e.record.subjectPresent⟩)

/-- D1-D12: an event audit records a later admissible audit of a firing event. -/
structure EventAudit {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) where
  horizon : 2 ≤ N
  auditor : C
  rule : R
  firingTime : Nat
  auditTime : Nat
  inWindow : 1 ≤ firingTime ∧ firingTime < N
  fired : rule ∈ ρ.fires (firingTime - 1)
  later : firingTime < auditTime
  inHorizon : auditTime ≤ N
  auditorPresent : auditor ∈ O.present (ρ.states auditTime)

/-- D1-D12: a rule audit is separate from an audit of a past firing event. -/
structure RuleAudit {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) where
  horizon : 2 ≤ N
  auditor : C
  rule : R
  auditTime : Nat
  inHorizon : 1 ≤ auditTime ∧ auditTime ≤ N
  auditorPresent : auditor ∈ O.present (ρ.states auditTime)

/-- D1-D12: the rule fires at least once in the audited window. -/
def Run.FiresInWindow {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (r : R) : Prop :=
  ∃ t, t < N-1 ∧ r ∈ ρ.fires t

/-- D1-D12: each firing event in the window has a later event audit. -/
def Run.RetrospectivelyAudited {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (records : Set (EventAudit ρ N)) (r : R) : Prop :=
  ρ.FiresInWindow N r ∧
  ∀ t, t < N-1 → r ∈ ρ.fires t →
    ∃ e : EventAudit ρ N, e ∈ records ∧ e.rule = r ∧ e.firingTime = t+1

/-- D1-D12: a rule audit exists no later than its first window firing. -/
def Run.ProspectivelyCertified {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (N : Nat) (records : Set (RuleAudit ρ N)) (r : R) : Prop :=
  ρ.FiresInWindow N r ∧
  ∃ a : RuleAudit ρ N, a ∈ records ∧ a.rule = r ∧
    ∀ t, t < N-1 → r ∈ ρ.fires t → a.auditTime ≤ t+1

end SelfCarried
