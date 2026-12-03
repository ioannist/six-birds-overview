import SixBirdsNeedles.AOR.AuditKernel

/-! Explicit, finite witness-producing operations. Their outputs carry typed
payloads; inference closure is a separate operation on the resulting ledger.
New demands may create unpaid defects, and no global completion is assumed. -/
namespace SixBirdsNeedles.AOR.WitnessOperations
open SixBirdsNeedles.AOR.AuditKernel
universe u

structure Batch (T : Theory.{u}) where
  demands : List T.Record
  certificates : List (Certificate T)

def applyBatch {T : Theory.{u}} (S : State T) (B : Batch T) : State T where
  demanded := fun r => S.demanded r ∨ r ∈ B.demands
  supplied := fun c => S.supplied c ∨ c ∈ B.certificates

def empty (T : Theory.{u}) : Batch T := ⟨[], []⟩
def append {T : Theory.{u}} (A B : Batch T) : Batch T :=
  ⟨A.demands ++ B.demands, A.certificates ++ B.certificates⟩

theorem state_ext {T : Theory.{u}} {S V : State T}
    (hd : ∀ r, S.demanded r ↔ V.demanded r)
    (hp : ∀ c, S.supplied c ↔ V.supplied c) : S = V := by
  have hd' : S.demanded = V.demanded := funext (fun r => propext (hd r))
  have hp' : S.supplied = V.supplied := funext (fun c => propext (hp c))
  cases S; cases V; simp_all

theorem apply_empty {T : Theory.{u}} (S : State T) : applyBatch S (empty T) = S := by
  apply state_ext <;> intro x <;> simp [applyBatch, empty]

theorem apply_append {T : Theory.{u}} (S : State T) (A B : Batch T) :
    applyBatch S (append A B) = applyBatch (applyBatch S A) B := by
  apply state_ext <;> intro x <;> simp [applyBatch, append, or_assoc]

theorem append_assoc {T : Theory.{u}} (A B C : Batch T) :
    append (append A B) C = append A (append B C) := by
  cases A; cases B; cases C
  simp [append, List.append_assoc]

theorem append_left_id {T : Theory.{u}} (B : Batch T) : append (empty T) B = B := by
  cases B; rfl

theorem append_right_id {T : Theory.{u}} (B : Batch T) : append B (empty T) = B := by
  cases B; simp [append, empty]

def Extends {T : Theory.{u}} (S V : State T) : Prop :=
  (∀ r, S.demanded r → V.demanded r) ∧ (∀ c, S.supplied c → V.supplied c)

theorem apply_extends {T : Theory.{u}} (S : State T) (B : Batch T) : Extends S (applyBatch S B) :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem reach_mono {T : Theory.{u}} {S V : State T} (h : Extends S V) :
    ∀ r, Reach S r → Reach V r := by
  intro r hr
  induction hr with
  | root hd => exact .root (h.1 _ hd)
  | step hr hd ih => exact .step ih hd

theorem paid_mono {T : Theory.{u}} {S V : State T} (h : Extends S V) :
    ∀ r, Paid S r → Paid V r := by
  rintro r ⟨s,p,hp⟩
  exact ⟨s,p,h.2 _ hp⟩

/-- Exact provenance of new payments. Every witness is old or explicitly
emitted by the operation, even after audit inference has been completed. -/
theorem paid_after_iff {T : Theory.{u}} (S : State T) (B : Batch T) (r : T.Record) :
    Paid (applyBatch S B) r ↔
      Paid S r ∨ ∃ c, c ∈ B.certificates ∧ c.1 = r := by
  constructor
  · rintro ⟨s,p,h⟩
    rcases h with h | h
    · exact Or.inl ⟨s,p,h⟩
    · exact Or.inr ⟨⟨r,s,p⟩,h,rfl⟩
  · rintro (⟨s,p,h⟩ | ⟨⟨a,s,p⟩,h,he⟩)
    · exact ⟨s,p,Or.inl h⟩
    · cases he; exact ⟨s,p,Or.inr h⟩

theorem completion_payment_origin {T : Theory.{u}} (S : State T) (B : Batch T) (r : T.Record) :
    ledger (applyBatch S B) (.discharged r) ↔
      Paid S r ∨ ∃ c, c ∈ B.certificates ∧ c.1 = r :=
  (discharged_iff_paid _ _).trans (paid_after_iff S B r)

/-- Previously accounted demands stay paid. Coverage is required only for
newly reachable demands, including all of their recursive dependencies. -/
theorem accounted_after_iff_fresh {T : Theory.{u}} (S : State T) (B : Batch T)
    (hS : Accounted S) :
    Accounted (applyBatch S B) ↔
      ∀ r, Reach (applyBatch S B) r → ¬ Reach S r → Paid (applyBatch S B) r := by
  constructor
  · intro h r hr _; exact h r hr
  · intro h r hr
    classical
    by_cases hold : Reach S r
    · exact paid_mono (apply_extends S B) r (hS r hold)
    · exact h r hr hold

/-- An operation may request more work. Sound typed outputs alone do not
assert that every newly declared obligation has been discharged. -/
theorem unpaid_demand_without_evidence {T : Theory.{u}} (S : State T) (r : T.Record)
    (hn : ¬ Paid S r) : ¬ Accounted (applyBatch S ⟨[r], []⟩) := by
  intro h
  have hp := h r (.root (Or.inr (by simp)))
  rcases (paid_after_iff S ⟨[r], []⟩ r).mp hp with hp | ⟨c,hc,_⟩
  · exact hn hp
  · cases hc

/-- Preconditions and supplied certificates live in the input type. The run
function must actually construct its finite output payloads. -/
structure Operation (T : Theory.{u}) where
  Input : State T → Type u
  run : (S : State T) → Input S → Batch T

/-- The second operation receives the state produced by the first. -/
def sequential {T : Theory.{u}} (A B : Operation T) : Operation T where
  Input := fun S => (i : A.Input S) × B.Input (applyBatch S (A.run S i))
  run := fun S input => append (A.run S input.1)
    (B.run (applyBatch S (A.run S input.1)) input.2)

theorem sequential_effect {T : Theory.{u}} (A B : Operation T) (S : State T)
    (i : (sequential A B).Input S) :
    applyBatch S ((sequential A B).run S i) =
      applyBatch (applyBatch S (A.run S i.1))
        (B.run (applyBatch S (A.run S i.1)) i.2) := apply_append _ _ _

end SixBirdsNeedles.AOR.WitnessOperations
