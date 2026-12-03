import ReceiptGeneration.Probe.Syntax

namespace ReceiptGeneration.Probe

structure Run (s : ProbeSort) where
  value : Value s
  trace : List Event

def event (E : Environment) {s : ProbeSort} (p : Code s) (v : Value s) : Event :=
  ⟨rootOp p,sourceOf E (rootOp p),pack v⟩

/-- Strict left-to-right tree execution. A projection executes its entire pair;
AND executes both operands. There is no implicit DAG sharing or short circuit. -/
def execute (E : Environment) : {s : ProbeSort} → Code s → Input → Run s
  | _, .lit b, _ => ⟨b,[event E (.lit b) b]⟩
  | _, .«public», z => ⟨publicValue z,[event E .«public» (publicValue z)]⟩
  | _, .sensorY, z => ⟨z.y,[event E .sensorY z.y]⟩
  | _, .publicCopy, z => ⟨publicValue z,[event E .publicCopy (publicValue z)]⟩
  | _, .neg p, z =>
      let a := execute E p z
      ⟨!a.value,a.trace ++ [event E (.neg p) (!a.value)]⟩
  | _, .conj p q, z =>
      let a := execute E p z
      let b := execute E q z
      ⟨a.value && b.value,a.trace ++ b.trace ++ [event E (.conj p q) (a.value && b.value)]⟩
  | _, .pair p q, z =>
      let a := execute E p z
      let b := execute E q z
      ⟨(a.value,b.value),a.trace ++ b.trace ++ [event E (.pair p q) (a.value,b.value)]⟩
  | _, .fst p, z =>
      let a := execute E p z
      ⟨a.value.1,a.trace ++ [event E (.fst p) a.value.1]⟩
  | _, .snd p, z =>
      let a := execute E p z
      ⟨a.value.2,a.trace ++ [event E (.snd p) a.value.2]⟩

/-- Permission preflight, followed by actual tree execution. Failure is none;
no failure-prefix trace is part of this API. -/
def eval (E : Environment) {s : ProbeSort} (p : Code s) (z : Input) : Option (Run s) :=
  if admitted E p then some (execute E p z) else none

theorem execute_value (E : Environment) {s : ProbeSort} (p : Code s) (z : Input) :
    (execute E p z).value = denote p z := by
  induction p <;> simp_all [execute,denote]

theorem RG_T5_eval (E : Environment) {s : ProbeSort} (p : Code s) (z : Input)
    (h : admitted E p = true) :
    eval E p z = some (execute E p z) ∧ (execute E p z).value = denote p z := by
  exact ⟨by simp [eval,h],execute_value E p z⟩

theorem eval_success_iff (E : Environment) {s : ProbeSort} (p : Code s) (z : Input) :
    (∃ r, eval E p z = some r) ↔ admitted E p = true := by
  cases h : admitted E p <;> simp [eval,h]

theorem unavailable_sensor (z : Input) : eval oldEnvironment Code.sensorY z = none := rfl

def opQuery : Op → Nat
  | .«public» | .sensorY | .publicCopy => 1
  | _ => 0

def traceQueries : List Event → Nat
  | [] => 0
  | e::es => opQuery e.op + traceQueries es

def queryCount : {s : ProbeSort} → Code s → Nat
  | _, .lit _ => 0
  | _, .«public» | _, .sensorY | _, .publicCopy => 1
  | _, .neg p => queryCount p
  | _, .conj p q => queryCount p + queryCount q
  | _, .pair p q => queryCount p + queryCount q
  | _, .fst p => queryCount p
  | _, .snd p => queryCount p

def nodes : {s : ProbeSort} → Code s → Nat
  | _, .lit _ | _, .«public» | _, .sensorY | _, .publicCopy => 1
  | _, .neg p => nodes p + 1
  | _, .conj p q => nodes p + nodes q + 1
  | _, .pair p q => nodes p + nodes q + 1
  | _, .fst p => nodes p + 1
  | _, .snd p => nodes p + 1

theorem traceQueries_append (a b : List Event) :
    traceQueries (a++b) = traceQueries a + traceQueries b := by
  induction a with
  | nil => simp [traceQueries]
  | cons e es ih => simp [traceQueries,ih,Nat.add_assoc]

theorem execute_queries (E : Environment) {s : ProbeSort} (p : Code s) (z : Input) :
    traceQueries (execute E p z).trace = queryCount p := by
  induction p <;> simp_all [execute,traceQueries_append,traceQueries,event,rootOp,opQuery,queryCount]

theorem execute_nodes (E : Environment) {s : ProbeSort} (p : Code s) (z : Input) :
    (execute E p z).trace.length = nodes p := by
  induction p <;> simp_all [execute,nodes,List.length_append,Nat.add_assoc]

end ReceiptGeneration.Probe
