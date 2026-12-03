import EffectiveReceipts.Basic

namespace EffectiveReceipts.OracleCode
/-- Oracle extension of the Kleene primitive/partial-recursion constructors.
`comp f g` evaluates g first. `mu f` searches k=0,1,... sequentially;
if an earlier call diverges, no later candidate is inspected. -/
inductive Code where
  | zero | succ | left | right | ask
  | pair : Code → Code → Code
  | comp : Code → Code → Code
  | prec : Code → Code → Code
  | mu : Code → Code
  deriving DecidableEq, Repr

def Code.size : Code → Nat
  | .zero | .succ | .left | .right | .ask => 1
  | .pair f g | .comp f g | .prec f g => 1 + f.size + g.size
  | .mu f => 1 + f.size

/-- Standard natural argument is unchanged. -/
def ident : Code := .pair .left .right

def constant : Nat → Code
  | 0 => .zero
  | n + 1 => .comp .succ (constant n)

/-- Addition takes the paired input (a,n). -/
def addition : Code := .prec ident (.comp .succ (.comp .right .right))
def nowhere : Code := .mu (constant 1)

/-- Canonical constructor tags 0..8; every valid code is positive. -/
def Code.encode : Code → Nat
  | .zero => 1 + Nat.pair 0 0
  | .succ => 1 + Nat.pair 1 0
  | .left => 1 + Nat.pair 2 0
  | .right => 1 + Nat.pair 3 0
  | .ask => 1 + Nat.pair 4 0
  | .pair f g => 1 + Nat.pair 5 (Nat.pair f.encode g.encode)
  | .comp f g => 1 + Nat.pair 6 (Nat.pair f.encode g.encode)
  | .prec f g => 1 + Nat.pair 7 (Nat.pair f.encode g.encode)
  | .mu f => 1 + Nat.pair 8 f.encode

/-- A total bounded parser. The full parser uses e units: subcodes are smaller
than the enclosing positive numeral. Generic round-trip is a Phase-2 obligation. -/
def decodeFuel : Nat → Nat → Option Code
  | 0, _ => none
  | _, 0 => none
  | fuel + 1, e + 1 =>
    let (tag, payload) := Nat.unpair e
    match tag with
    | 0 => if payload = 0 then some .zero else none
    | 1 => if payload = 0 then some .succ else none
    | 2 => if payload = 0 then some .left else none
    | 3 => if payload = 0 then some .right else none
    | 4 => if payload = 0 then some .ask else none
    | 5 => do
        let (a,b) := Nat.unpair payload
        return .pair (← decodeFuel fuel a) (← decodeFuel fuel b)
    | 6 => do
        let (a,b) := Nat.unpair payload
        return .comp (← decodeFuel fuel a) (← decodeFuel fuel b)
    | 7 => do
        let (a,b) := Nat.unpair payload
        return .prec (← decodeFuel fuel a) (← decodeFuel fuel b)
    | 8 => do return .mu (← decodeFuel fuel payload)
    | _ => none

def decode (e : Nat) : Option Code := decodeFuel e e

def codeOfIndex (e : Nat) : Code := (decode e).getD nowhere

theorem decode_zero_invalid : decode 0 = none := rfl
theorem encode_zero : Code.encode .zero = 1 := rfl
end EffectiveReceipts.OracleCode
