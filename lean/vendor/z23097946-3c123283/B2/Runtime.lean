import B2.Representation
import B2.Certificates

/-! A table-reading engine and an intentionally inadequate hold-state engine.
Admission is not an adequacy flag. Counts describe the linked table model only.
Source identities below are resident capabilities, not live numeric oracles. -/
namespace B2.Runtime
open Stored
open Certificates (SourceRef)

inductive Engine where
  | table
  | hold
  deriving DecidableEq, Repr

structure Probe (α : Type) where
  value : α
  heads : Nat
  cell : Option Nat

/-- This function obtains its output from stored constructors and lookup. -/
def tableStep {σ : Signature} {n : Nat} (t : Table σ n) (a : σ.Command) (x : Fin n) :
    Probe (Option (Fin n)) :=
  let row := t.steps.probe a
  let cell := row.1.probe x
  { value := untag cell.1 (by simpa [row, cell] using t.bounded.1 a x)
    heads := row.2 + cell.2
    cell := some cell.1 }

def evaluateStep {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (a : σ.Command) (x : Fin n) : Probe (Option (Fin n)) :=
  match engine with
  | .table => tableStep t a x
  | .hold => ⟨some x, 0, none⟩

def evaluateRead {σ : Signature} {n : Nat} (t : Table σ n) (i : σ.Observation) (x : Fin n) :
    Probe (σ.Value i) :=
  let row := t.reads.probe i
  let cell := row.1.probe x
  { value := ⟨cell.1, by simpa [row, cell] using t.bounded.2 i x⟩
    heads := row.2 + cell.2
    cell := some cell.1 }

@[simp] theorem tableStep_value {σ : Signature} {n : Nat} (t : Table σ n)
    (a : σ.Command) (x : Fin n) : (tableStep t a x).value = t.system.step a x := by
  simp [tableStep, Table.system]

@[simp] theorem tableStep_heads {σ : Signature} {n : Nat} (t : Table σ n)
    (a : σ.Command) (x : Fin n) : (tableStep t a x).heads = a.val + x.val + 2 := by
  simp [tableStep, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

@[simp] theorem evaluateRead_value {σ : Signature} {n : Nat} (t : Table σ n)
    (i : σ.Observation) (x : Fin n) : (evaluateRead t i x).value = t.system.read i x := by
  apply Fin.ext
  simp [evaluateRead, Table.system]

@[simp] theorem evaluateRead_heads {σ : Signature} {n : Nat} (t : Table σ n)
    (i : σ.Observation) (x : Fin n) : (evaluateRead t i x).heads = i.val + x.val + 2 := by
  simp [evaluateRead, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def charge (engine : Engine) (a x : Nat) : Nat :=
  match engine with
  | .table => a + x + 2
  | .hold => 0

@[simp] theorem evaluateStep_charge {σ : Signature} {n : Nat} (engine : Engine)
    (t : Table σ n) (a : σ.Command) (x : Fin n) :
    (evaluateStep engine t a x).heads = charge engine a.val x.val := by
  cases engine <;> simp [evaluateStep, charge]

def system {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n) : System σ (Fin n) where
  step := fun a x => (evaluateStep engine t a x).value
  read := fun i x => (evaluateRead t i x).value

/-- Actual primitive equation for compiled data; not a record assuming it. -/
theorem B2_T4_step {σ : Signature} {n : Nat} (S : System σ (Fin n))
    (a : σ.Command) (x : Fin n) : (evaluateStep .table (tabulate S) a x).value = S.step a x := by
  simp [evaluateStep]

theorem B2_T4_read {σ : Signature} {n : Nat} (S : System σ (Fin n))
    (i : σ.Observation) (x : Fin n) : (evaluateRead (tabulate S) i x).value = S.read i x := by simp

/-- Local equations after an explicitly supplied nonidentity coordinate map.
All invariant runtime coordinates are covered, not just initialized images. -/
theorem compiled_coordinates_step {σ : Signature} {X : Type} (E : FiniteCarrier X)
    (S : System σ X) (a : σ.Command) (c : Fin E.size) :
    ((evaluateStep .table (tabulate (Coordinates.presentation E S).system) a c).value).map E.decode =
      S.step a (E.decode c) := by
  rw [B2_T4_step]
  exact Coordinates.local_step E S a c

theorem compiled_coordinates_read {σ : Signature} {X : Type} (E : FiniteCarrier X)
    (S : System σ X) (i : σ.Observation) (c : Fin E.size) :
    (evaluateRead (tabulate (Coordinates.presentation E S).system) i c).value = S.read i (E.decode c) := by
  rw [B2_T4_read]
  rfl

/-- The raw carrier is Nat; its valid-state invariant is the full range [0,n). -/
def Invariant (n x : Nat) : Prop := x < n

def rawStep {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (a x : Nat) : Except AdmissionIssue (Option Nat) :=
  if ha : a < σ.commands then
    if hx : x < n then .ok ((evaluateStep engine t ⟨a,ha⟩ ⟨x,hx⟩).value.map Fin.val)
    else .error (.illTyped "state outside invariant")
  else .error (.illTyped "undeclared command")

theorem rawStep_invariant {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (a x y : Nat) (h : rawStep engine t a x = .ok (some y)) : Invariant n y := by
  unfold rawStep at h
  split at h
  · split at h
    · rename_i ha hx
      cases he : (evaluateStep engine t ⟨a,ha⟩ ⟨x,hx⟩).value with
      | none => simp [he] at h
      | some z =>
        simp [he] at h
        subst y
        exact z.isLt
    · contradiction
  · contradiction

structure Requirements where
  permissions : List Nat := []
  sources : List SourceRef := []
  deriving DecidableEq, Repr

structure Policy (σ : Signature) where
  command : σ.Command → Requirements
  observation : σ.Observation → Requirements

structure Environment where
  permissions : List Nat := []
  sources : List SourceRef := []
  storageBytes : Nat := 0

/-- Availability is relative to these finite supplied lists; no external
source authenticity, physical occurrence, or computational oracle is assumed. -/
def Allowed (r : Requirements) (e : Environment) : Prop :=
  (∀ p, p ∈ r.permissions → p ∈ e.permissions) ∧
  (∀ s, s ∈ r.sources → s ∈ e.sources)

def firstMissing [DecidableEq α] (available : List α) : List α → Option α
  | [] => none
  | x :: xs => if x ∈ available then firstMissing available xs else some x

@[simp] theorem firstMissing_none [DecidableEq α] (available required : List α) :
    firstMissing available required = none ↔ ∀ x, x ∈ required → x ∈ available := by
  induction required with
  | nil => simp [firstMissing]
  | cons x xs ih =>
    by_cases hx : x ∈ available <;> simp [firstMissing, hx, ih]

theorem firstMissing_sound [DecidableEq α] {available required : List α} {x : α}
    (h : firstMissing available required = some x) : x ∈ required ∧ x ∉ available := by
  induction required with
  | nil => simp [firstMissing] at h
  | cons y ys ih =>
    by_cases hy : y ∈ available
    · have h' : firstMissing available ys = some x := by simpa [firstMissing,hy] using h
      exact ⟨List.mem_cons_of_mem y (ih h').1, (ih h').2⟩
    · have he : y = x := by simpa [firstMissing,hy] using h
      subst x
      exact ⟨by simp,hy⟩

def checkRequirements (r : Requirements) (e : Environment) : Except AdmissionIssue Unit :=
  match firstMissing e.permissions r.permissions with
  | some p => .error (.missingPermission p)
  | none => match firstMissing e.sources r.sources with
    | some s => .error (.missingSource s.source s.version)
    | none => .ok ()

theorem checkRequirements_iff (r : Requirements) (e : Environment) :
    checkRequirements r e = .ok () ↔ Allowed r e := by
  unfold checkRequirements
  cases hp : firstMissing e.permissions r.permissions with
  | some p =>
    have hn := (firstMissing_sound hp).2
    have hm := (firstMissing_sound hp).1
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hn (h.1 p hm))
  | none =>
    cases hs : firstMissing e.sources r.sources with
    | some s =>
      have hn := (firstMissing_sound hs).2
      have hm := (firstMissing_sound hs).1
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hn (h.2 s hm))
    | none =>
      exact ⟨fun _ => ⟨(firstMissing_none _ _).mp hp,(firstMissing_none _ _).mp hs⟩,
        fun _ => rfl⟩

def Policy.allRequirements {σ : Signature} (p : Policy σ) : Requirements where
  permissions := ((List.finRange σ.commands).flatMap (fun a => (p.command a).permissions)) ++
    ((List.finRange σ.observations).flatMap (fun i => (p.observation i).permissions))
  sources := ((List.finRange σ.commands).flatMap (fun a => (p.command a).sources)) ++
    ((List.finRange σ.observations).flatMap (fun i => (p.observation i).sources))

theorem Policy.command_allowed {σ : Signature} (p : Policy σ) (e : Environment)
    (h : Allowed p.allRequirements e) (a : σ.Command) : Allowed (p.command a) e := by
  constructor
  · intro v hv
    apply h.1 v
    simp only [Policy.allRequirements, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨a, by simp, hv⟩
  · intro v hv
    apply h.2 v
    simp only [Policy.allRequirements, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨a, by simp, hv⟩

theorem Policy.observation_allowed {σ : Signature} (p : Policy σ) (e : Environment)
    (h : Allowed p.allRequirements e) (i : σ.Observation) : Allowed (p.observation i) e := by
  constructor
  · intro v hv
    apply h.1 v
    simp only [Policy.allRequirements, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨i, by simp, hv⟩
  · intro v hv
    apply h.2 v
    simp only [Policy.allRequirements, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨i, by simp, hv⟩

structure Event (σ : Signature) (n : Nat) where
  command : σ.Command
  before : Fin n
  result : Option (Fin n)
  cell : Option Nat
  heads : Nat
  permissions : List Nat
  sources : List SourceRef

def event {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (a : σ.Command) (x : Fin n) : Event σ n :=
  let r := evaluateStep engine t a x
  ⟨a,x,r.value,r.cell,r.heads,(p.command a).permissions,(p.command a).sources⟩

inductive Stop (σ : Signature) (n : Nat) where
  | done (state : Fin n)
  | undefined (command : σ.Command) (state : Fin n)
  | budget (command : σ.Command) (state : Fin n) (required : Nat)
  | capability (command : σ.Command) (state : Fin n) (issue : AdmissionIssue)

structure Run (σ : Signature) (n : Nat) where
  stop : Stop σ n
  trace : List (Event σ n)
  remaining : Nat

def traceHeads {σ : Signature} {n : Nat} : List (Event σ n) → Nat
  | [] => 0
  | e :: es => e.heads + traceHeads es

def Run.spent {σ : Signature} {n : Nat} (r : Run σ n) : Nat := traceHeads r.trace

/-- Preflight exact table-head charge before lookup, then capability checks.
Semantic undefinedness is charged and traced; a budget rejection is not a step.
The returned prefix survives every subsequent failure. -/
def execute {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) : List σ.Command → Fin n → Nat → Run σ n
  | [], x, budget => ⟨.done x, [], budget⟩
  | a :: w, x, budget =>
    let needed := charge engine a.val x.val
    if needed > budget then ⟨.budget a x needed, [], budget⟩ else
    match checkRequirements (p.command a) env with
    | .error issue => ⟨.capability a x issue, [], budget⟩
    | .ok _ =>
      let ev := event engine t p a x
      match ev.result with
      | none => ⟨.undefined a x, [ev], budget - needed⟩
      | some y =>
        let r := execute engine t p env w y (budget - needed)
        { r with trace := ev :: r.trace }

/-- Independent small-step derivation, binding the actual engine, table,
environment, budget, submitted word and trace. No specification occurs here. -/
inductive Executes {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) : List σ.Command → Fin n → Nat → Run σ n → Prop where
  | nil (x b) : Executes engine t p env [] x b ⟨.done x,[],b⟩
  | budget (a w x b) (h : charge engine a.val x.val > b) :
      Executes engine t p env (a::w) x b ⟨.budget a x (charge engine a.val x.val),[],b⟩
  | denied (a w x b issue) (hc : charge engine a.val x.val ≤ b)
      (hp : checkRequirements (p.command a) env = .error issue) :
      Executes engine t p env (a::w) x b ⟨.capability a x issue,[],b⟩
  | undefined (a w x b) (hc : charge engine a.val x.val ≤ b)
      (hp : checkRequirements (p.command a) env = .ok ())
      (hu : (event engine t p a x).result = none) :
      Executes engine t p env (a::w) x b
        ⟨.undefined a x,[event engine t p a x],b-charge engine a.val x.val⟩
  | step (a w x y b r) (hc : charge engine a.val x.val ≤ b)
      (hp : checkRequirements (p.command a) env = .ok ())
      (hy : (event engine t p a x).result = some y)
      (tail : Executes engine t p env w y (b-charge engine a.val x.val) r) :
      Executes engine t p env (a::w) x b {r with trace := event engine t p a x :: r.trace}

theorem B2_T4_execution {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command) (x : Fin n) (budget : Nat) :
    Executes engine t p env w x budget (execute engine t p env w x budget) := by
  induction w generalizing x budget with
  | nil => exact .nil x budget
  | cons a w ih =>
    rw [execute]
    split
    · rename_i hb
      exact .budget a w x budget hb
    · rename_i hb
      have hc : charge engine a.val x.val ≤ budget := Nat.le_of_not_gt hb
      split
      · rename_i issue hp
        exact .denied a w x budget issue hc hp
      · rename_i u hp
        cases u
        dsimp only
        split
        · rename_i hv
          exact .undefined a w x budget hc hp hv
        · rename_i y hv
          exact .step a w x y budget _ hc hp hv (ih y _)

/-- Budget-limited readout is separate from a positive observation at undefined
word execution; it needs an actual state and never manufactures a default. -/
def observe {σ : Signature} {n : Nat} (t : Table σ n) (p : Policy σ) (env : Environment)
    (i : σ.Observation) (x : Fin n) (budget : Nat) : Except AdmissionIssue (Probe (σ.Value i)) :=
  let needed := i.val + x.val + 2
  if needed > budget then .error (.insufficientBudget needed budget) else
  match checkRequirements (p.observation i) env with
  | .error issue => .error issue
  | .ok _ => .ok (evaluateRead t i x)

end B2.Runtime
