import C4.Builder.Machine
/-! Bounded management blobs cross the OLD raw pair. Copying a blob is not
identical to transferring it: each bit has two actual codec calls and debits. -/
namespace C4.Builder.Channel
open C4.Examples.Codec

def byteBits (n : Nat) : List Nat := (List.range 8).map (fun k=>(n/(2^(7-k)))%2)
def readByte (xs : List Nat) : Nat := xs.foldl (fun n b=>2*n+b) 0

def frames (payload : List Nat) : List (List Nat) := (payload.length::payload).map byteBits

def decodeFrames (xs : List (List Nat)) : Option (List Nat) :=
 match xs.map readByte with
 | []=>none
 | n::ys=>if 0<n ∧ n≤8 ∧ n=ys.length then some ys else none

 set_option maxRecDepth 100000 in
 theorem C4_T4_byte_roundtrip (n : Fin 256) : readByte (byteBits n.val)=n.val := by
   revert n
   decide

 theorem C4_T4_byte_roundtrip_nat (n : Nat) (h:n<256) : readByte (byteBits n)=n :=
 C4_T4_byte_roundtrip ⟨n,h⟩

 theorem C4_T4_frame_roundtrip (payload : List Nat)
    (h:0<payload.length ∧ payload.length≤8) (bytes:∀ n∈payload,n<256) :
    decodeFrames (frames payload)=some payload := by
   have all : ∀ n ∈ payload.length :: payload, readByte (byteBits n) = n := by
     intro n hn
     rcases List.mem_cons.mp hn with eq|hm
     · subst n
       apply C4_T4_byte_roundtrip_nat
       omega
     · exact C4_T4_byte_roundtrip_nat n (bytes n hm)
   have mapId : ∀ (ys : List Nat), (∀ n ∈ ys, readByte (byteBits n) = n) →
       ys.map (fun n=>readByte (byteBits n))=ys := by
     intro ys
     induction ys with
     | nil=>intro _;rfl
     | cons a ys ih=>
       intro hh
       simp only [List.map_cons]
       rw [hh a (by simp), ih (by intro n hn; exact hh n (by simp [hn]))]
   have mapped : ((payload.length::payload).map byteBits).map readByte=payload.length::payload := by
     rw [List.map_map]
     exact mapId _ all
   simp only [decodeFrames,frames,mapped]
   simp [h.1,h.2]

 theorem C4_T4_raw_bit_return (b : Fin 2) :
    (interpret [16,0] [b.val,0]).bind (interpret [32,0])=some [b.val,0] :=
 C4_T1_codec_raw b

structure BitTransfer where
 sender : Result
 receiver : Option Result
 deriving DecidableEq,Repr

def transferBit (b : Nat) (sa sb : Nat) (send receive engine : Bool) : BitTransfer :=
 let e:=C4.Examples.Codec.run [16,0] [b,0] sa send engine
 ⟨e,e.output.map (fun wire=>C4.Examples.Codec.run [32,0] wire sb receive engine)⟩

 theorem C4_T4_metered_bit (b : Fin 2) (sa sb : Nat) :
   (transferBit b.val (sa+1) (sb+1) true true true).sender.wallet=sa ∧
   ((transferBit b.val (sa+1) (sb+1) true true true).receiver.map Result.wallet)=some sb ∧
   ((transferBit b.val (sa+1) (sb+1) true true true).receiver.bind Result.output)=some [b.val,0] := by
 fin_cases b <;> simp [transferBit,C4.Examples.Codec.run,codes,interpret,bits]

 theorem C4_T4_receiver_refusal_does_not_refund_sender :
    (transferBit 1 2 2 true false true).sender.wallet=1 ∧
    ((transferBit 1 2 2 true false true).receiver.map Result.wallet)=some 2 := by decide

 theorem C4_T4_fixed_message_volumes :
    (frames [0,1,2]).flatten.length=32 ∧
    (frames [4,7,1,2]).flatten.length=40 := by decide

 theorem C4_T4_corrupt_message_is_not_same_transfer :
    decodeFrames (frames [0,1,2])≠decodeFrames (frames [0,1,3]) := by decide
end C4.Builder.Channel
