import EffectiveReceipts.Effective.Jump

/-! Templates build frozen Code syntax; parameter holes insert ordinary quoted
naturals. Their index compiler is an actual pure Prim program. -/
namespace EffectiveReceipts.Receipt
open OracleCode Effective

inductive CodeTemplate where
  | fixed : Code → CodeTemplate
  | quoted : Prim → CodeTemplate
  | pair : CodeTemplate → CodeTemplate → CodeTemplate
  | comp : CodeTemplate → CodeTemplate → CodeTemplate
  | prec : CodeTemplate → CodeTemplate → CodeTemplate
  | mu : CodeTemplate → CodeTemplate

namespace CodeTemplate

def instantiate (n : Nat) : CodeTemplate → Code
  | .fixed c => c
  | .quoted p => quote (p.eval (fun _=>false) n)
  | .pair p q => .pair (instantiate n p) (instantiate n q)
  | .comp p q => .comp (instantiate n p) (instantiate n q)
  | .prec p q => .prec (instantiate n p) (instantiate n q)
  | .mu p => .mu (instantiate n p)

def pure : CodeTemplate → Prop
  | .fixed _ => True
  | .quoted p => p.noAsk=true
  | .pair p q | .comp p q | .prec p q => pure p ∧ pure q
  | .mu p => pure p

def indexProgram : CodeTemplate → Prim
  | .fixed c => syntaxEncoding c
  | .quoted p => .comp Generated.quoteIndex p
  | .pair p q => numeralNode 5 (.pair p.indexProgram q.indexProgram)
  | .comp p q => numeralNode 6 (.pair p.indexProgram q.indexProgram)
  | .prec p q => numeralNode 7 (.pair p.indexProgram q.indexProgram)
  | .mu p => numeralNode 8 p.indexProgram

/-- A compositional correctness interface for template index programs. Keeping
large generated templates behind named components avoids elaborating their
fully flattened syntax trees. -/
def IndexCorrect (T : CodeTemplate) : Prop :=
  ∀ (A : Oracle) (n : Nat), Prim.eval A T.indexProgram n = (T.instantiate n).encode

theorem indexCorrect_fixed (c : Code) : IndexCorrect (.fixed c) := by
  intro A n
  exact syntaxEncoding_value A c n

theorem indexCorrect_quoted (p : Prim) (hp : p.noAsk = true) :
    IndexCorrect (.quoted p) := by
  intro A n
  simp [IndexCorrect, indexProgram, instantiate, Prim.eval, quote_index_value,
    Prim.eval_oracleFree p hp A (fun _ => false)]

theorem indexCorrect_pair {p q : CodeTemplate}
    (hp : IndexCorrect p) (hq : IndexCorrect q) : IndexCorrect (.pair p q) := by
  intro A n
  simp only [indexProgram, instantiate, numeralNode_value, Prim.eval, hp A n, hq A n,
    Code.encode]

theorem indexCorrect_comp {p q : CodeTemplate}
    (hp : IndexCorrect p) (hq : IndexCorrect q) : IndexCorrect (.comp p q) := by
  intro A n
  simp only [indexProgram, instantiate, numeralNode_value, Prim.eval, hp A n, hq A n,
    Code.encode]

theorem indexCorrect_prec {p q : CodeTemplate}
    (hp : IndexCorrect p) (hq : IndexCorrect q) : IndexCorrect (.prec p q) := by
  intro A n
  simp only [indexProgram, instantiate, numeralNode_value, Prim.eval, hp A n, hq A n,
    Code.encode]

theorem indexCorrect_mu {p : CodeTemplate} (hp : IndexCorrect p) :
    IndexCorrect (.mu p) := by
  intro A n
  simp only [indexProgram, instantiate, numeralNode_value, hp A n, Code.encode]

theorem indexProgram_correct (T : CodeTemplate) (h:T.pure) (A : Oracle) (n : Nat) :
    Prim.eval A T.indexProgram n=(T.instantiate n).encode := by
  induction T with
  | fixed c => exact syntaxEncoding_value A c n
  | quoted p =>
      simp [indexProgram,instantiate,Prim.eval,quote_index_value,
        Prim.eval_oracleFree p h A (fun _=>false)]
  | pair p q hp hq | comp p q hp hq | prec p q hp hq =>
      simp [indexProgram,instantiate,numeralNode_value,Prim.eval,Code.encode,hp h.1,hq h.2]
  | mu p hp => simp [indexProgram,instantiate,numeralNode_value,Code.encode,hp h]

theorem indexProgram_pure (T : CodeTemplate) (h:T.pure) : T.indexProgram.noAsk=true := by
  induction T with
  | fixed c => exact syntaxEncoding_pure c
  | quoted p =>
      simp [indexProgram,Prim.noAsk,Generated.quoteIndex_pure]
      exact h
  | pair p q hp hq | comp p q hp hq | prec p q hp hq =>
      simp [indexProgram,numeralNode,Prim.noAsk,quotePrim_pure,hp h.1,hq h.2]
  | mu p hp => simp [indexProgram,numeralNode,Prim.noAsk,quotePrim_pure,hp h]
end CodeTemplate
end EffectiveReceipts.Receipt
