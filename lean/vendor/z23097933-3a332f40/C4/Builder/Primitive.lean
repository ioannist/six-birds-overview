import C4.Examples.Codec
/-! C4's carried Boolean primitive language. It is NOT C3's observation-recipe
language even when both use the byte list [0,1,2]. Opcode 2 here is XOR. -/
namespace C4.Builder

def validBytes (xs : List Nat) (cap : Nat := 8) : Bool :=
 decide (0<xs.length ∧ xs.length≤cap) && xs.all (fun n=>decide (n<256))

def ownPairs : List (List Nat) := [[0,0],[0,1],[1,0],[1,1]]
def wires : List (List Nat) := [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]]
def wire (n : Nat) : List Nat := [n/4,(n/2)%2,n%2]
def number (xs : List Nat) : Nat := 4*xs[0]!+2*xs[1]!+xs[2]!

def instruction (op : Nat) (own stack : List Nat) : Option (List Nat) :=
 match op,stack with
 | 0,_ => some (stack++[own[0]!])
 | 1,_ => some (stack++[own[1]!])
 | 2,_ => if stack.length<2 then none else
     some (stack.take (stack.length-2) ++ [(stack[stack.length-2]!+stack[stack.length-1]!)%2])
 | 3,_ => if stack=[] then none else
     some (stack.take (stack.length-1) ++ [1-stack[stack.length-1]!])
 | 4,_ => some (stack++[0])
 | 5,_ => some (stack++[1])
 | _,_ => none

def evalStack (own : List Nat) : List Nat → List Nat → Option (List Nat)
 | [],s=>some s
 | op::ops,s=>(instruction op own s).bind (evalStack own ops)

def eval (code own : List Nat) : Option Nat :=
 (evalStack own code []).bind (fun s=>match s with | [b]=>some b | _=>none)

def spentSteps (own : List Nat) : List Nat → List Nat → Nat
 | [],_=>0
 | op::ops,s=>1+(match instruction op own s with | none=>0 | some t=>spentSteps own ops t)

structure BitResult where
 output : Option Nat
 error : Option String
 tests : Nat
 work : Nat
 deriving DecidableEq,Repr

def runBit (code own : List Nat) (tests : Nat) : BitResult :=
 if !validBytes code || !code.all (fun op=>decide (op<6)) then ⟨none,some "invalid_primitive",tests,0⟩ else
 if own.length≠2 ∨ ¬ C4.Examples.Codec.bits own then ⟨none,some "primitive_input",tests,0⟩ else
 if tests=0 then ⟨none,some "test_quota",0,0⟩ else
 let n:=2+spentSteps own code []
 match evalStack own code [] with
 | none=>⟨none,some "stack",tests-1,n⟩
 | some [b]=>⟨some b,none,tests-1,n⟩
 | some _=>⟨none,some "stack_result",tests-1,n⟩

 theorem C4_T4_eval_append (own a b s : List Nat) :
   evalStack own (a++b) s=(evalStack own a s).bind (evalStack own b) := by
   induction a generalizing s with
   | nil=>rfl
   | cons x xs ih=>
     simp only [List.cons_append,evalStack]
     cases h:instruction x own s <;> simp [h,ih]

 theorem C4_T4_bit_work_bound (own code s : List Nat) : spentSteps own code s≤code.length := by
   induction code generalizing s with
   | nil=>simp [spentSteps]
   | cons op ops ih=>
     simp only [spentSteps,List.length_cons]
     cases instruction op own s with
     | none=>simp
     | some t=>simpa [Nat.add_comm] using Nat.succ_le_succ (ih t)

 theorem C4_T4_seed_xor (b a : Fin 2) :
   runBit [0,1,2] [b.val,a.val] 1=⟨some ((b.val+a.val)%2),none,0,5⟩ := by
   fin_cases b <;> fin_cases a <;> decide

 theorem C4_T4_seed_needs_two_operands : eval [2] [0,0]=none := by decide
 theorem C4_T4_no_primitive_free_call : (runBit [0,1,2] [0,0] 0).error=some "test_quota" := by decide
 theorem C4_T4_distinct_primitive_not_ignored :
   (runBit [0,1,2] [0,1] 1).output≠(runBit [0] [0,1] 1).output := by decide
 theorem C4_T4_wire_number (w : Fin 8) : number (wire w.val)=w.val := by fin_cases w <;> decide

end C4.Builder
