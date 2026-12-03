import C4.Examples.Codec
import C4.Contract.Finite
namespace C4.Examples.CodecContract
open C4.Contract.Finite C4.Examples.Codec

/-- Interpreter return values and actual counted work define the row. -/
def row (enc dec : List Nat) (a : Nat) :
    Option (List (C4.Contract.Finite.Effect × Rat)) :=
 let first:=run enc [a,0] 8 true true
 first.output.bind (fun wire=>
   let second:=run dec wire 8 true true
   second.output.bind (fun out=>match out with
    | [b,0]=>some [(⟨b,b,0,first.work+second.work⟩,1)]
    | _=>none))

def machine (enc dec : List Nat) : Machine :=
 ⟨2,2,2,([0,1,0,1].map (row enc dec)),[0]⟩

def actual : Data :=
 ⟨machine [16,0] [32,0],machine [17,1] [33,1],[0,1],[0,1],[(0,0),(1,1)],
   [true,true,true,true],[[0],[1],[0],[1]],8,4⟩

set_option maxRecDepth 100000 in
theorem C4_T2_ready_runtime_valid : actual.valid=true := by
  norm_num [Data.valid, Machine.valid, actual, machine, row, run, interpret, bits, codes]

set_option maxRecDepth 100000 in
theorem C4_T2_ready_runtime_preserves : contractCheck actual=true := by
  norm_num [contractCheck, oldCheck, replacementCheck, pairGate, Data.promise,
    matchExists, Data.matches, Machine.row, actual, machine, row, run, interpret, bits, codes]
  constructor
  · intro s hs a ha
    interval_cases s <;> interval_cases a <;> decide
  · constructor
    · intro a ha
      interval_cases a <;> decide
    · intro a ha
      interval_cases a <;> decide

theorem C4_T2_actual_raw_work (a : Fin 2) :
 row [16,0] [32,0] a.val=some [(⟨a.val,a.val,0,8⟩,1)] := by
 fin_cases a <;> decide

theorem C4_T2_actual_frame_work (a : Fin 2) :
 row [17,1] [33,1] a.val=some [(⟨a.val,a.val,0,12⟩,1)] := by
 fin_cases a <;> decide

end C4.Examples.CodecContract
