import EffectiveReceipts.Oracle.Code

namespace EffectiveReceipts.OracleCode
structure Query where
  index : Nat
  answer : Bool
  deriving DecidableEq, Repr

inductive Frame where
  | pairLeft (g : Code) (input : Nat)
  | pairRight (leftValue : Nat)
  | compose (f : Code)
  | recursion (g : Code) (parameter target nextIndex : Nat)
  | search (f : Code) (parameter candidate : Nat)
  deriving DecidableEq, Repr

inductive Job where
  | call (code : Code) (input : Nat)
  | ret (value : Nat)
  deriving DecidableEq, Repr

structure Config where
  job : Job
  stack : List Frame
  deriving DecidableEq, Repr

inductive StepResult where
  | halt (value : Nat)
  | next (state : Config) (query : Option Query)
  deriving DecidableEq, Repr

/-- One deterministic abstract-machine dispatch, with at most one oracle query. -/
def step (A : Oracle) (s : Config) : StepResult :=
  match s.job with
  | .call p x =>
    match p with
    | .zero => .next ⟨.ret 0, s.stack⟩ none
    | .succ => .next ⟨.ret (x+1), s.stack⟩ none
    | .left => .next ⟨.ret (Nat.unpair x).1, s.stack⟩ none
    | .right => .next ⟨.ret (Nat.unpair x).2, s.stack⟩ none
    | .ask => .next ⟨.ret (bit (A x)), s.stack⟩ (some ⟨x,A x⟩)
    | .pair f g => .next ⟨.call f x, .pairLeft g x :: s.stack⟩ none
    | .comp f g => .next ⟨.call g x, .compose f :: s.stack⟩ none
    | .prec f g =>
      let (a,n) := Nat.unpair x
      .next ⟨.call f a, .recursion g a n 0 :: s.stack⟩ none
    | .mu f => .next ⟨.call f (Nat.pair x 0), .search f x 0 :: s.stack⟩ none
  | .ret v =>
    match s.stack with
    | [] => .halt v
    | .pairLeft g x :: rest => .next ⟨.call g x, .pairRight v :: rest⟩ none
    | .pairRight a :: rest => .next ⟨.ret (Nat.pair a v), rest⟩ none
    | .compose f :: rest => .next ⟨.call f v, rest⟩ none
    | .recursion g a n i :: rest =>
      if i < n then
        .next ⟨.call g (Nat.pair a (Nat.pair i v)), .recursion g a n (i+1) :: rest⟩ none
      else .next ⟨.ret v, rest⟩ none
    | .search f a i :: rest =>
      if v = 0 then .next ⟨.ret i, rest⟩ none
      else .next ⟨.call f (Nat.pair a (i+1)), .search f a (i+1) :: rest⟩ none

inductive RunResult where
  | done (value : Nat) (queries : List Query) (dispatches : Nat)
  | pending (state : Config) (queries : List Query) (dispatches : Nat)
  deriving DecidableEq, Repr

/-- Fuel limits abstract dispatch count, not bit time. A pending run is not rejection. -/
def runFrom (A : Oracle) : Nat → Config → List Query → Nat → RunResult
  | 0, s, history, used => .pending s history.reverse used
  | fuel+1, s, history, used =>
    match step A s with
    | .halt v => .done v history.reverse (used+1)
    | .next t none => runFrom A fuel t history (used+1)
    | .next t (some q) => runFrom A fuel t (q::history) (used+1)

def run (A : Oracle) (fuel : Nat) (p : Code) (x : Nat) : RunResult :=
  runFrom A fuel ⟨.call p x, []⟩ [] 0

/-- Bounded observation; no success observed does not decide its domain. -/
def output? : RunResult → Option Nat
  | .done y _ _ => some y
  | .pending _ _ _ => none

def evalBounded (A : Oracle) (e x fuel : Nat) : Option Nat :=
  output? (run A fuel (codeOfIndex e) x)

/-- Domain convention, not a proved c.e./universality assertion in Phase 0. -/
def domain (A : Oracle) (e : Nat) : Set Nat :=
  {x | ∃ fuel y, evalBounded A e x fuel = some y}

theorem run_zero_pending (A : Oracle) (p : Code) (x : Nat) :
    run A 0 p x = .pending ⟨.call p x, []⟩ [] 0 := rfl

theorem step_ask (A : Oracle) (x : Nat) (stack : List Frame) :
    step A ⟨.call .ask x, stack⟩ =
      .next ⟨.ret (bit (A x)), stack⟩ (some ⟨x,A x⟩) := rfl

theorem run_ask_two (A : Oracle) (x : Nat) :
    run A 2 .ask x = .done (bit (A x)) [⟨x,A x⟩] 2 := rfl

theorem run_succ_two (A : Oracle) (x : Nat) :
    run A 2 .succ x = .done (x+1) [] 2 := rfl
end EffectiveReceipts.OracleCode
