import C4.Builder.Channel

/-! Actual old-channel interpreter for the two contributed messages. Every bit
consumes the returned encoder and decoder results and records both expenditures.
The byte-length framing is the original declared management ABI. -/
namespace C4.History.Communication
open C4.Examples.Codec C4.Builder.Channel
structure Result where
 received : Option (List Nat)
 sender : Nat
 receiver : Nat
 workSender : Nat
 workReceiver : Nat
 deriving DecidableEq,Repr

def bits : List Nat→Nat→Nat→Result
 | [],a,b=>⟨some [],a,b,0,0⟩
 | v::vs,a,b=>
   let en:=C4.Examples.Codec.run [16,0] [v,0] a true true
   match en.output with
   | none=>⟨none,en.wallet,b,en.work,0⟩
   | some actualWire=>
     let de:=C4.Examples.Codec.run [32,0] actualWire b true true
     match de.output with
     | some [received,0]=>
       let tail:=bits vs en.wallet de.wallet
       ⟨tail.received.map (fun xs=>received::xs),tail.sender,tail.receiver,
         en.work+tail.workSender,de.work+tail.workReceiver⟩
     | _=>⟨none,en.wallet,de.wallet,en.work,de.work⟩

def send(payload:List Nat)(a b:Nat):Result:=
 let all:=(frames payload).flatten
 let result:=bits all a b
 let received:=result.received.bind (fun rs=>
   decodeFrames ((List.range (payload.length+1)).map (fun j=>(rs.drop (8*j)).take 8)))
 {result with received:=received}

 theorem C4_T5_actual_operation_message :
 send [0,1,2] 128 128=⟨some [0,1,2],96,96,128,128⟩ := by decide
 theorem C4_T5_actual_return_message :
 send [4,7,1,2] 96 96=⟨some [4,7,1,2],56,56,160,160⟩ := by decide
 theorem C4_T5_insufficient_receiver_keeps_sender_spend :
 let r:=send [0,1,2] 128 0
 r.received=none ∧ r.sender=127 ∧ r.receiver=0 ∧ r.workSender=4 := by decide
 theorem C4_T5_message_change_not_erased :
 (send [0,1,2] 128 128).received≠(send [0,1,3] 128 128).received := by decide
end C4.History.Communication
