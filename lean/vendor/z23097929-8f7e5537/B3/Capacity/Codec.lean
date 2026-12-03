import B3.Capacity

/-! Actual self-delimiting lane serialization. Each finite lane has a unary
length delimiter followed by its data; a six-lane record rejects trailing bits.
This codec proves representability, not a universal optimal code size. -/
namespace B3.Capacity.Codec

def unary : Nat → List Bool
  | 0 => [false]
  | n+1 => true :: unary n

def getNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (getNat xs).map (fun p => (p.1+1,p.2))

theorem getNat_unary (n : Nat) (tail : List Bool) :
    getNat (unary n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,getNat,ih]

def getBits : Nat → List Bool → Option (List Bool × List Bool)
  | 0, xs => some ([],xs)
  | _+1, [] => none
  | n+1, b::xs => (getBits n xs).map (fun p => (b::p.1,p.2))

theorem getBits_append (xs tail : List Bool) :
    getBits xs.length (xs++tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [getBits,ih]

def putLane (xs : List Bool) := unary xs.length ++ xs

def getLane (xs : List Bool) : Option (List Bool × List Bool) := do
  let (n,rest) ← getNat xs
  getBits n rest

theorem lane_roundtrip (xs tail : List Bool) :
    getLane (putLane xs ++ tail) = some (xs,tail) := by
  simp [getLane,putLane,List.append_assoc,getNat_unary,getBits_append]

def encode (v : Image) : List Bool :=
  putLane v.1 ++ putLane v.2.1 ++ putLane v.2.2.1 ++ putLane v.2.2.2.1 ++
    putLane v.2.2.2.2.1 ++ putLane v.2.2.2.2.2

def decode (xs : List Bool) : Option Image := do
  let (a,r1) ← getLane xs
  let (b,r2) ← getLane r1
  let (c,r3) ← getLane r2
  let (d,r4) ← getLane r3
  let (e,r5) ← getLane r4
  let (f,tail) ← getLane r5
  if tail = [] then some (a,b,c,d,e,f) else none

theorem B3_T4_codec (v : Image) : decode (encode v) = some v := by
  rcases v with ⟨a,b,c,d,e,f⟩
  have hf : getLane (putLane f) = some (f,[]) := by simpa using lane_roundtrip f []
  simp [decode,encode,List.append_assoc,lane_roundtrip,hf]

theorem codec_injective : Function.Injective encode := by
  intro x y h
  have hh := congrArg decode h
  rw [B3_T4_codec,B3_T4_codec] at hh
  exact Option.some.inj hh

theorem unary_length (n : Nat) : (unary n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,ih,Nat.add_assoc]

theorem lane_length (xs : List Bool) : (putLane xs).length = 2*xs.length+1 := by
  simp [putLane,unary_length]; omega

def payload (v : Image) := v.1.length+v.2.1.length+v.2.2.1.length+
  v.2.2.2.1.length+v.2.2.2.2.1.length+v.2.2.2.2.2.length

theorem encode_length (v : Image) : (encode v).length = 2*payload v+6 := by
  simp [encode,payload,List.length_append,lane_length]; omega

end B3.Capacity.Codec
