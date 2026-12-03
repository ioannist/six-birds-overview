import C1.Receipt.Law
import C1.Transport.Wire

namespace C1.Receipt
open C1 Execution Protocol

/-- Law append is separately conditional; this theorem concerns actual selected
execution with the exact same source fixture/provider and full boundary. -/
theorem C1_T5_recorded_append (c:Config nf mf nb mb) (provider:Provider)
    (s:State nf nb) (a b:List (Fin 2)) (middle finish:State nf nb)
    (left right:List (Protocol.Event nf nb))
    (ha:JudgedWord c provider s a (middle,left))
    (hb:JudgedWord c provider middle b (finish,right)) :
    JudgedWord c provider s (a++b) (finish,left++right) := by
  apply (C1_T4_judged_word _ _ _ _ _).mpr
  have h1:run c provider s a=(middle,left):=(C1_T4_judged_word _ _ _ _ _).mp ha
  have h2:run c provider middle b=(finish,right):=(C1_T4_judged_word _ _ _ _ _).mp hb
  rw [C1_T4_run_append,h1]
  simpa [h2]

theorem C1_T5_append_history (prior left right:List (Protocol.Event nf nb)) :
    prior++(left++right)=(prior++left)++right := by simp [List.append_assoc]

theorem C1_T5_append_cost (left right:List (Protocol.Event nf nb)) :
    workSum (left++right)=workSum left+workSum right := workSum_append _ _

/-- Denotational translation is a different object from an executed resend. -/
structure Conversion (nf nb:Nat) where
  before:Protocol.State nf nb
  after:Protocol.State nf nb
  work:Nat
  sourceEvents:List Execution.Key

def convertBoundary (s:Protocol.State nf nb) (rename:Key→Key) (cells:Nat) : Conversion nf nb :=
  let n:=cells+s.used.length+1
  ⟨s,{s with used:=s.used.map rename,tick:=s.tick+1,work:=s.work+n},n,[]⟩

theorem C1_T5_conversion_charged (s:Protocol.State nf nb) (rename:Key→Key) (cells:Nat) :
    (convertBoundary s rename cells).after.work=s.work+(convertBoundary s rename cells).work ∧
    (convertBoundary s rename cells).after.tick=s.tick+1 ∧
    (convertBoundary s rename cells).sourceEvents=[] := ⟨rfl,rfl,rfl⟩

theorem C1_T5_conversion_nonzero (s:Protocol.State nf nb) (rename:Key→Key) (cells:Nat) :
    0<(convertBoundary s rename cells).work := by simp [convertBoundary]

/-- The returned conversion state is literally the consumer input. The code
conversion/transport relation is supplied separately by the actual row mapper;
this theorem cannot erase or replace the starting state by a desired output. -/
def continueConverted (c:Config nf mf nb mb) (p:Provider) (v:Conversion nf nb) (w:List (Fin 2)) :=
  run c p v.after w

theorem C1_T5_conversion_consumer (c:Config nf mf nb mb) (p:Provider)
    (s:State nf nb) (rename:Key→Key) (cells:Nat) (w:List (Fin 2)) :
    (continueConverted c p (convertBoundary s rename cells) w).1.work=
      s.work+(convertBoundary s rename cells).work+
        workSum (continueConverted c p (convertBoundary s rename cells) w).2 := by
  exact C1_T4_run_meter c p (convertBoundary s rename cells).after w

/-- A budget that fits the old code need not fit a recoding with positive work.
This does not affect semantic or history translation. -/
theorem same_meaning_not_same_budget :
    (61:Nat)≤61 ∧ ¬(62:Nat)≤61 := by decide

end C1.Receipt
