import C4.Square.Finite
namespace C4.Examples.Codec

inductive Fault where
 | invalidCode | denied | quotaEmpty | engineMissing | malformedData | format
 deriving DecidableEq,Repr

structure Result where
 admitted : Bool
 output : Option (List Nat)
 fault : Option Fault
 wallet : Nat
 work : Nat
 events : List Nat
 deriving DecidableEq,Repr

def codes : List (List Nat) := [[16,0],[16,1],[17,0],[17,1],[32,0],[32,1],[33,0],[33,1]]
def bits (data : List Nat) : Bool := data.all (fun n=>decide (n<2))

def interpret (code data : List Nat) : Option (List Nat) :=
 if bits data then
 match code,data with
 | [16,0],[b,0]=>some [b]
 | [16,1],[b,0]=>some [1-b]
 | [17,0],[b,a]=>some [b,a,(b+a)%2]
 | [17,1],[b,a]=>some [1-b,a,(b+a)%2]
 | [32,0],[b]=>some [b,0]
 | [32,1],[b]=>some [1-b,0]
 | [33,0],[p,a,c]=>if c=(p+a)%2 then some [p,a] else none
 | [33,1],[p,a,c]=>if c=(1-p+a)%2 then some [1-p,a] else none
 | _,_=>none
 else none

def run (code data : List Nat) (wallet : Nat) (permitted engine : Bool) : Result :=
 if code∉codes then ⟨false,none,some .invalidCode,wallet,0,[]⟩ else
 if !permitted then ⟨false,none,some .denied,wallet,0,[]⟩ else
 if wallet=0 then ⟨false,none,some .quotaEmpty,wallet,0,[]⟩ else
 if !engine then ⟨true,none,some .engineMissing,wallet-1,2,[0,1]⟩ else
 if !(bits data) then ⟨true,none,some .malformedData,wallet-1,3,[0,1,2]⟩ else
 let out:=interpret code data
 ⟨true,out,if out.isSome then none else some .format,wallet-1,
   if code=[17,0] ∨ code=[17,1] ∨ code=[33,0] ∨ code=[33,1] then 6 else 4,[0,1,2]⟩

 theorem C4_T1_codec_raw (b : Fin 2) :
    (interpret [16,0] [b.val,0]).bind (interpret [32,0])=some [b.val,0] := by
   fin_cases b <;> decide

 theorem C4_T1_codec_flip (b : Fin 2) :
    (interpret [16,1] [b.val,0]).bind (interpret [32,1])=some [b.val,0] := by
   fin_cases b <;> decide

 theorem C4_T1_codec_frame (b a : Fin 2) :
    (interpret [17,1] [b.val,a.val]).bind (interpret [33,1])=some [b.val,a.val] := by
   fin_cases b <;> fin_cases a <;> decide

 theorem C4_T1_crossed_codec :
    (interpret [16,1] [0,0]).bind (interpret [32,0])=some [1,0] := by decide

 theorem C4_T1_same_shape_wrong_meaning :
    (interpret [16,1] [0,0]).bind (interpret [32,0])≠some [0,0] := by decide

 theorem C4_T1_observation_can_hide :
    (fun _ : Option (List Nat)=>()) ((interpret [16,1] [0,0]).bind (interpret [32,0])) =
    (fun _ : Option (List Nat)=>()) (some [0,0]) := rfl

 theorem C4_T1_bad_frame_refused : interpret [33,1] [1,1,0]=none := by decide

 theorem C4_T1_engine_failure_keeps_debit :
    run [17,1] [0,1] 3 true false=⟨true,none,some .engineMissing,2,2,[0,1]⟩ := by decide

 theorem C4_T1_denied_is_not_executed_fault :
    (run [17,1] [0,1] 3 false true).admitted=false ∧
    (run [17,1] [0,1] 3 true false).admitted=true := by decide

 theorem C4_T1_frame_gains_pair_scope :
    interpret [16,0] [0,1]=none ∧ interpret [17,1] [0,1]=some [1,1,1] := by decide

/-- Declared parameterized policy family, not a new grammar. -/
def policy (invert : Bool) (last : Bool) : Bool := if invert then !last else last
 theorem C4_T1_parameter_control : policy false false=false ∧ policy true false=true := by decide

 theorem C4_T1_run_debit (code data : List Nat) (wallet : Nat) (permitted engine : Bool)
    (h : (run code data wallet permitted engine).admitted=true) :
    (run code data wallet permitted engine).wallet=wallet-1 := by
   unfold run at h ⊢
   split_ifs at h ⊢ <;> simp_all


 theorem C4_T1_identity_input_square (b : Fin 2) :
    (interpret [16,0] [b.val,0]).bind (interpret [32,0])=
    (interpret [17,1] [b.val,0]).bind (interpret [33,1]) := by
   rw [C4_T1_codec_raw b]
   symm
   simpa using C4_T1_codec_frame b (0 : Fin 2)

end C4.Examples.Codec
