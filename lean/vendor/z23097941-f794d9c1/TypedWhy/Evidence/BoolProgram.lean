import TypedWhy.Evidence.Execution
namespace TypedWhy

inductive BoolProgram (n : Nat) where
  | constant (b : Bool)
  | input (i : Fin n)
  | neg (p : BoolProgram n)
  | conj (p q : BoolProgram n)
  | xor (p q : BoolProgram n)
  deriving DecidableEq, Repr

structure ProgramEnvironment (n : Nat) where
  available : Fin n → Bool
  allowConjunction : Bool
  inputSource : Fin n → SourceRef
  constructorSource : SourceRef
  programSource : SourceRef

def BoolProgram.admitted {n : Nat} (env : ProgramEnvironment n) : BoolProgram n → Bool
  | .constant _ => true
  | .input i => env.available i
  | .neg p => p.admitted env
  | .conj p q => env.allowConjunction && p.admitted env && q.admitted env
  | .xor p q => p.admitted env && q.admitted env

def BoolProgram.denote {n : Nat} (w : Valuation n) : BoolProgram n → Bool
  | .constant b => b
  | .input i => w i
  | .neg p => !(p.denote w)
  | .conj p q => p.denote w && q.denote w
  | .xor p q => Bool.xor (p.denote w) (q.denote w)

def BoolProgram.nodes {n : Nat} : BoolProgram n → Nat
  | .constant _ => 1
  | .input _ => 1
  | .neg p => p.nodes + 1
  | .conj p q => p.nodes + q.nodes + 1
  | .xor p q => p.nodes + q.nodes + 1

structure ProgramEvent (n : Nat) where
  node : BoolProgram n
  value : Bool
  source : SourceRef
  deriving DecidableEq, Repr

def programEvent {n : Nat} (env : ProgramEnvironment n) (w : Valuation n)
    (p : BoolProgram n) : ProgramEvent n :=
  ⟨p,p.denote w,match p with | .input i => env.inputSource i | _ => env.constructorSource⟩

/-- Exact postorder trace. Both conjunction arguments are evaluated. -/
def BoolProgram.trace {n : Nat} (env : ProgramEnvironment n) (w : Valuation n) :
    BoolProgram n → List (ProgramEvent n)
  | .constant b => [programEvent env w (.constant b)]
  | .input i => [programEvent env w (.input i)]
  | .neg p => p.trace env w ++ [programEvent env w (.neg p)]
  | .conj p q => p.trace env w ++ q.trace env w ++ [programEvent env w (.conj p q)]
  | .xor p q => p.trace env w ++ q.trace env w ++ [programEvent env w (.xor p q)]

def boolExecution {n m : Nat} (env : ProgramEnvironment n) (valuation : Fin m → Valuation n) :
    ExecutionModel (Fin m) Bool where
  Code := BoolProgram n
  Trace := List (ProgramEvent n)
  eval := fun p x => if p.admitted env then some (p.denote (valuation x),p.trace env (valuation x)) else none

theorem bool_execution_equation {n m : Nat} (env : ProgramEnvironment n)
    (v : Fin m → Valuation n) (p : BoolProgram n) (h : p.admitted env = true) (x : Fin m) :
    (boolExecution env v).eval p x = some (p.denote (v x),p.trace env (v x)) := by
  simp [boolExecution,h]

theorem program_trace_length {n : Nat} (env : ProgramEnvironment n) (w : Valuation n)
    (p : BoolProgram n) : (p.trace env w).length = p.nodes := by
  induction p with
  | constant b => rfl
  | input i => rfl
  | neg p ih => simp [BoolProgram.trace,BoolProgram.nodes,ih]
  | conj p q ip iq => simp [BoolProgram.trace,BoolProgram.nodes,ip,iq] <;> omega
  | xor p q ip iq => simp [BoolProgram.trace,BoolProgram.nodes,ip,iq] <;> omega

/-- AND-free syntax is affine over two Boolean inputs. The finite parity
identity proves AND is absent from the entire affine grammar, not a node cap. -/
def parity4 (f : Bool → Bool → Bool) : Bool :=
  Bool.xor (Bool.xor (f false false) (f true false))
    (Bool.xor (f false true) (f true true))

theorem parity_const (b : Bool) : parity4 (fun _ _ => b) = false := by cases b <;> decide

theorem parity_not (f : Bool → Bool → Bool) (h : parity4 f = false) :
    parity4 (fun x y => !(f x y)) = false := by
  simp only [parity4] at h ⊢
  generalize f false false = a at h ⊢
  generalize f true false = b at h ⊢
  generalize f false true = c at h ⊢
  generalize f true true = d at h ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Program agreement alone proves an evaluation, not that every output is true. -/
def identityBoolExecution : ExecutionModel Bool Bool where
  Code := Unit
  Trace := Unit
  eval := fun _ x => some (x,())

theorem program_agreement_not_universal_truth :
    Nonempty (ProgramEvidence identityBoolExecution () [false,true] id) ∧
    ¬ (∀ x : Bool, x = true) := by
  constructor
  · exact ⟨⟨fun _ => (),fun _ _ => rfl⟩⟩
  · intro h; have := h false; contradiction

end TypedWhy
