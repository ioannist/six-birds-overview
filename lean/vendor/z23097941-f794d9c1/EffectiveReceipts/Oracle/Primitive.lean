import EffectiveReceipts.Oracle.Relative
import EffectiveReceipts.Oracle.Adequacy

/-! A total sublanguage, not an extension of the frozen machine. Its structural
translation uses only the existing eight non-search constructors. -/
namespace EffectiveReceipts.OracleCode

inductive Prim where
  | zero | succ | left | right | ask
  | pair : Prim → Prim → Prim
  | comp : Prim → Prim → Prim
  | prec : Prim → Prim → Prim
  deriving DecidableEq, Repr

namespace Prim

def toCode : Prim → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right | .ask => .ask
  | .pair f g => .pair f.toCode g.toCode
  | .comp f g => .comp f.toCode g.toCode
  | .prec f g => .prec f.toCode g.toCode

def eval (A : Oracle) : Prim → Nat → Nat
  | .zero,_ => 0
  | .succ,x => x+1
  | .left,x => (Nat.unpair x).1
  | .right,x => (Nat.unpair x).2
  | .ask,x => bit (A x)
  | .pair f g,x => Nat.pair (eval A f x) (eval A g x)
  | .comp f g,x => eval A f (eval A g x)
  | .prec f g,x =>
      let (a,n) := Nat.unpair x
      Nat.rec (eval A f a) (fun i z => eval A g (Nat.pair a (Nat.pair i z))) n

def noAsk : Prim → Bool
  | .ask => false
  | .pair f g | .comp f g | .prec f g => f.noAsk && g.noAsk
  | _ => true

theorem sem_toCode (A : Oracle) (p : Prim) (x : Nat) :
    sem A p.toCode x = Part.some (p.eval A x) := by
  induction p generalizing x with
  | zero | succ | left | right | ask => rfl
  | pair f g hf hg => simp [toCode,eval,sem,hf,hg]
  | comp f g hf hg => simp [toCode,eval,sem,hf,hg]
  | prec f g hf hg =>
      simp only [toCode,eval,sem]
      generalize (Nat.unpair x).1=a
      induction (Nat.unpair x).2 with
      | zero => exact hf a
      | succ n ih =>
          simp only [Nat.rec_add_one]
          rw [ih]
          simp [hg]

theorem total (A : Oracle) (p : Prim) (x : Nat) :
    ∃n qs k, run A n p.toCode x=.done (p.eval A x) qs k :=
  (run_correct A p.toCode x (p.eval A x)).mpr (by simp [sem_toCode])

theorem eval_oracleFree (p : Prim) (hp : p.noAsk=true) (A B : Oracle) :
    p.eval A=p.eval B := by
  induction p with
  | zero | succ | left | right => rfl
  | ask => simp [noAsk] at hp
  | pair f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      funext x;simp [eval,hf hfg.1,hg hfg.2]
  | comp f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      funext x;simp [eval,hf hfg.1,hg hfg.2]
  | prec f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      funext x;simp [eval,hf hfg.1,hg hfg.2]

/-- A generated oracle-free primitive program is an ordinary primitive-recursive
function, not merely an arbitrary total function stored in a record. -/
theorem eval_primrec (p : Prim) (hp : p.noAsk=true) (A : Oracle) :
    Nat.Primrec (p.eval A) := by
  induction p with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | ask => simp [noAsk] at hp
  | pair f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      exact Nat.Primrec.pair (hf hfg.1) (hg hfg.2)
  | comp f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      simpa [eval] using Nat.Primrec.comp (hf hfg.1) (hg hfg.2)
  | prec f g hf hg =>
      have hfg := Bool.and_eq_true_iff.mp hp
      simpa [eval, Nat.unpaired] using Nat.Primrec.prec (hf hfg.1) (hg hfg.2)

end Prim
end EffectiveReceipts.OracleCode
