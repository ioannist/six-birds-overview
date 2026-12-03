import B2.Runtime

/-! Actual counters for this implementation only: stored byte length, unary
scanner visits, payload-cell count, linked-table head visits. No claim about
CPU time, bit complexity, allocator overhead, optimality or acquisition price. -/
namespace B2.Runtime
open Stored

@[simp] theorem charge_bound {σ : Signature} {n : Nat} (engine : Engine)
    (a : σ.Command) (x : Fin n) : charge engine a.val x.val ≤ σ.commands + n := by
  cases engine with
  | hold => simp [charge]
  | table =>
    have ha := a.isLt
    have hx := x.isLt
    simp [charge]
    omega

theorem read_charge_bound {σ : Signature} {n : Nat} (t : Table σ n)
    (i : σ.Observation) (x : Fin n) : (evaluateRead t i x).heads ≤ σ.observations + n := by
  rw [evaluateRead_heads]
  have hi := i.isLt
  have hx := x.isLt
  omega

/-- Counted work is exactly debited even on semantic or capability failure. -/
theorem Executes.conservation {σ : Signature} {n : Nat} {engine : Engine} {t : Table σ n}
    {p : Policy σ} {env : Environment} {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) : r.spent + r.remaining = b := by
  induction h with
  | nil => simp [Run.spent, traceHeads]
  | budget => simp [Run.spent, traceHeads]
  | denied => simp [Run.spent, traceHeads]
  | undefined a w x b hc hp hu =>
    simp only [Run.spent, traceHeads, event, evaluateStep_charge, Nat.add_zero]
    omega
  | step a w x y b r hc hp hy tail ih =>
    simp only [Run.spent, traceHeads, event, evaluateStep_charge] at *
    omega

theorem Executes.trace_length {σ : Signature} {n : Nat} {engine : Engine} {t : Table σ n}
    {p : Policy σ} {env : Environment} {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) : r.trace.length ≤ w.length := by
  induction h <;> simp_all

theorem Executes.work_bound {σ : Signature} {n : Nat} {engine : Engine} {t : Table σ n}
    {p : Policy σ} {env : Environment} {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) : r.spent ≤ w.length * (σ.commands + n) := by
  induction h with
  | nil => simp [Run.spent, traceHeads]
  | budget => simp [Run.spent, traceHeads]
  | denied => simp [Run.spent, traceHeads]
  | undefined a w x b hc hp hu =>
    have bound := charge_bound engine a x
    simp only [Run.spent, traceHeads, event, evaluateStep_charge, Nat.add_zero,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  | step a w x y b r hc hp hy tail ih =>
    have bound := charge_bound engine a x
    simp only [Run.spent, traceHeads, event, evaluateStep_charge,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

/-- No occurrence in the actual returned trace uses a missing capability. -/
theorem Executes.trace_licensed {σ : Signature} {n : Nat} {engine : Engine} {t : Table σ n}
    {p : Policy σ} {env : Environment} {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) :
    ∀ ev, ev ∈ r.trace → Allowed ⟨ev.permissions, ev.sources⟩ env := by
  induction h with
  | nil => simp
  | budget => simp
  | denied => simp
  | undefined a w x b hc hp hu =>
    intro ev he
    simp only [List.mem_singleton] at he
    subst ev
    exact (checkRequirements_iff _ _).mp hp
  | step a w x y b r hc hp hy tail ih =>
    intro ev he
    rcases List.mem_cons.mp he with he | he
    · subst ev; exact (checkRequirements_iff _ _).mp hp
    · exact ih ev he

def Stop.semantic {σ : Signature} {n : Nat} : Stop σ n → Prop
  | .done _ => True
  | .undefined _ _ => True
  | .budget _ _ _ => False
  | .capability _ _ _ => False

/-- Enough declared lookup budget rules out resource refusal; it does not make
an undefined partial command defined. All requested capabilities are required. -/
theorem Executes.sufficient_budget {σ : Signature} {n : Nat} {engine : Engine} {t : Table σ n}
    {p : Policy σ} {env : Environment} {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) (hg : Allowed p.allRequirements env)
    (hb : w.length * (σ.commands + n) ≤ b) : r.stop.semantic := by
  revert hb
  induction h with
  | nil => intro _; trivial
  | budget a w x b hc =>
    intro hb
    have bound := charge_bound engine a x
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hb
    omega
  | denied a w x b issue hc hp =>
    intro _
    have hok := (checkRequirements_iff _ _).mpr (p.command_allowed env hg a)
    rw [hok] at hp
    contradiction
  | undefined => intro _; trivial
  | step a w x y b r hc hp hy tail ih =>
    intro hb
    apply ih
    have bound := charge_bound engine a x
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hb
    omega

/-- Unconditional budget safety and the finite-word work bound for the actual
function. This is internal runtime/resource correctness, not T5 readback. -/
theorem B2_T4_cost {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command) (x : Fin n) (b : Nat) :
    let r := execute engine t p env w x b
    r.spent ≤ b ∧ r.spent ≤ w.length * (σ.commands + n) ∧ r.trace.length ≤ w.length := by
  have h := B2_T4_execution engine t p env w x b
  have hc := h.conservation
  exact ⟨by omega, h.work_bound, h.trace_length⟩

structure SetupProfile where
  storedBytes : Nat
  decodedPayloadCells : Nat
  parsedByteVisits : Nat

def setupProfile {σ : Signature} (d : Data σ) : SetupProfile :=
  ⟨(encode d).length, d.states * (σ.commands + σ.observations),
    (Wire.scanCount 0 (encode d)).2⟩

theorem B2_T4_setup {σ : Signature} (d : Data σ) :
    (setupProfile d).storedBytes = Wire.byteSize (encodeTokens d) ∧
    (setupProfile d).parsedByteVisits = (encode d).length ∧
    (setupProfile d).decodedPayloadCells = d.states * (σ.commands + σ.observations) := by
  refine ⟨by simp [setupProfile, encode], ?_, rfl⟩
  apply Wire.scanCount_success
  exact Wire.decode_encode (encodeTokens d)

end B2.Runtime
