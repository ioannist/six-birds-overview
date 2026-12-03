import EffectiveReceipts.Landing.Trace
import EffectiveReceipts.Oracle.Relative
import EffectiveReceipts.Support.Program

namespace EffectiveReceipts.Landing
open OracleCode

/-- A true branch is evaluated once; an unselected partial program is not run. -/
def guard (p : Code) : Code := .prec ident (.comp p .left)
def notBit : Code := .comp (.prec (constant 1) .zero) (.pair .zero ident)
def branch (p q : Code) : Code :=
  .comp (guard q) (.pair
    (.comp (guard p) (.pair .left (.comp notBit .right))) .right)
def choose (test p q : Code) : Code := .comp (branch p q) (.pair ident test)

 theorem guard_zero (A : Oracle) (p : Code) (x : Nat) :
     Traced A (guard p) (Nat.pair x 0) x [] := .prec_zero (traced_ident A x)
 theorem guard_one {A p x y qs} (h : Traced A p x y qs) :
     Traced A (guard p) (Nat.pair x 1) y qs := by
  have hleft : Traced A .left (Nat.pair x (Nat.pair 0 x)) x [] := by
    simpa using Traced.left (A := A) (Nat.pair x (Nat.pair 0 x))
  have hstep : Traced A (.comp p .left) (Nat.pair x (Nat.pair 0 x)) y qs :=
    Traced.comp hleft h
  simpa [guard] using Traced.prec_succ (guard_zero A p x) hstep

 theorem notBit_false (A : Oracle) : Traced A notBit 0 1 [] := by
  apply Traced.comp (Traced.pair (.zero 0) (traced_ident A 0))
  exact .prec_zero (.comp (.zero 0) (.succ 0))
 theorem notBit_true (A : Oracle) : Traced A notBit 1 0 [] := by
  apply Traced.comp (Traced.pair (.zero 1) (traced_ident A 1))
  exact .prec_succ (.prec_zero (.comp (.zero 0) (.succ 0))) (.zero _)

 theorem branch_false {A p q x y qs} (h : Traced A p x y qs) :
     Traced A (branch p q) (Nat.pair x 0) y qs := by
  unfold branch
  let input := Nat.pair x 0
  have hleft : Traced A .left input x [] := by
    simpa [input] using Traced.left (A := A) input
  have hright : Traced A .right input 0 [] := by
    simpa [input] using Traced.right (A := A) input
  have hnot : Traced A (.comp notBit .right) input 1 [] := by
    simpa using Traced.comp hright (notBit_false A)
  have hguardInput : Traced A (.pair .left (.comp notBit .right)) input
      (Nat.pair x 1) [] := by
    simpa using Traced.pair hleft hnot
  have hp : Traced A (.comp (guard p) (.pair .left (.comp notBit .right)))
      input y qs := by
    simpa using Traced.comp hguardInput (guard_one h)
  have houterInput : Traced A
      (.pair (.comp (guard p) (.pair .left (.comp notBit .right))) .right)
      input (Nat.pair y 0) qs := by
    simpa using Traced.pair hp hright
  simpa [input] using Traced.comp houterInput (guard_zero A q y)

 theorem branch_true {A p q x y qs} (h : Traced A q x y qs) :
     Traced A (branch p q) (Nat.pair x 1) y qs := by
  unfold branch
  let input := Nat.pair x 1
  have hleft : Traced A .left input x [] := by
    simpa [input] using Traced.left (A := A) input
  have hright : Traced A .right input 1 [] := by
    simpa [input] using Traced.right (A := A) input
  have hnot : Traced A (.comp notBit .right) input 0 [] := by
    simpa using Traced.comp hright (notBit_true A)
  have hguardInput : Traced A (.pair .left (.comp notBit .right)) input
      (Nat.pair x 0) [] := by
    simpa using Traced.pair hleft hnot
  have hp : Traced A (.comp (guard p) (.pair .left (.comp notBit .right)))
      input x [] := by
    simpa using Traced.comp hguardInput (guard_zero A p x)
  have houterInput : Traced A
      (.pair (.comp (guard p) (.pair .left (.comp notBit .right))) .right)
      input (Nat.pair x 1) [] := by
    simpa using Traced.pair hp hright
  simpa [input] using Traced.comp houterInput (guard_one h)

 theorem choose_false {A test p q x y s t}
     (hs : Traced A test x 0 s) (ht : Traced A p x y t) :
     Traced A (choose test p q) x y (s++t) := by
  simpa [choose] using Traced.comp (Traced.pair (traced_ident A x) hs) (branch_false ht)
 theorem choose_true {A test p q x y s t}
     (hs : Traced A test x 1 s) (ht : Traced A q x y t) :
     Traced A (choose test p q) x y (s++t) := by
  simpa [choose] using Traced.comp (Traced.pair (traced_ident A x) hs) (branch_true ht)

/-- Verifier receives pair(original input, extracted boundary). -/
def oneCall (e s b v : Code) : Code :=
  .comp v (.pair ident (.comp b (.comp s e)))

 theorem oneCall_sem (A : Oracle) (e s b v : Code) (x : Nat) :
     sem A (oneCall e s b v) x =
       (sem A e x).bind (fun y=>(sem A s y).bind (fun z=>
       (sem A b z).bind (fun w=>sem A v (Nat.pair x w)))) := by
  simp [oneCall,sem,sem_ident,Part.bind_assoc]

 theorem oneCall_trace {A e s b v x y z w o te ts tb tv}
     (he : Traced A e x y te) (hs : Traced A s y z ts)
     (hb : Traced A b z w tb) (hv : Traced A v (Nat.pair x w) o tv) :
     Traced A (oneCall e s b v) x o (te++ts++tb++tv) := by
  simpa [oneCall,List.append_assoc] using
    Traced.comp (Traced.pair (traced_ident A x) (Traced.comp (Traced.comp he hs) hb)) hv

 theorem no_free_landing (A : Oracle) (e s b v : Code) :
     RecursiveIn {characteristic A} (sem A (oneCall e s b v)) :=
  sem_recursiveIn A (oneCall e s b v)

/-- Recursive syntax substitution with an actual code for each oracle call. -/
def replaceAsk (a : Code) : Code → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .ask => a
  | .pair p q => .pair (replaceAsk a p) (replaceAsk a q)
  | .comp p q => .comp (replaceAsk a p) (replaceAsk a q)
  | .prec p q => .prec (replaceAsk a p) (replaceAsk a q)
  | .mu p => .mu (replaceAsk a p)

 theorem replaceAsk_sem (A B : Oracle) (a : Code)
     (ha : sem B a=characteristic A) (p : Code) :
     sem B (replaceAsk a p)=sem A p := by
  induction p with
  | zero | succ | left | right => rfl
  | ask => exact ha
  | pair p q hp hq | comp p q hp hq | prec p q hp hq =>
      funext x; simp [replaceAsk,sem,hp,hq]
  | mu p hp => funext x; simp [replaceAsk,sem,hp]

 def double : Code := .comp (.prec .zero
   (.comp .succ (.comp .succ (.comp .right .right)))) (.pair .zero ident)
 def queryChannel (source : Bool) : Code :=
   .comp .ask (if source then .comp .succ double else double)
 def channel (source : Bool) (p : Code) : Code := replaceAsk (queryChannel source) p

 theorem double_sem (A : Oracle) (x : Nat) : sem A double x=Part.some (2*x) := by
  simp only [double,sem,sem_ident]
  induction x with
  | zero => simp
  | succ x ih => simp_all [sem]; omega

 theorem channel_sem (A M : Oracle) (source : Bool) (p : Code) :
     sem (oracleJoin A M) (channel source p)=sem (if source then M else A) p := by
  apply replaceAsk_sem
  funext x
  have heven : 2 * x / 2 = x := by omega
  have hodd : (2 * x + 1) / 2 = x := by omega
  cases source <;>
    simp [queryChannel,sem,double_sem,characteristic,oracleJoin,bit,heven,hodd]

 def sourceLanding (e s b v : Code) : Code :=
   oneCall (channel false e) (channel true s) (channel false b) (channel false v)

 theorem target_strength_bound (A M : Oracle) (e s b v : Code) :
     RecursiveIn {characteristic (oracleJoin A M)}
       (fun x=>(sem A e x).bind (fun y=>(sem M s y).bind
       (fun z=>(sem A b z).bind (fun w=>sem A v (Nat.pair x w))))) := by
  have h := sem_recursiveIn (oracleJoin A M) (sourceLanding e s b v)
  convert h using 1
  funext x
  simp [sourceLanding,oneCall_sem,channel_sem]
end EffectiveReceipts.Landing
