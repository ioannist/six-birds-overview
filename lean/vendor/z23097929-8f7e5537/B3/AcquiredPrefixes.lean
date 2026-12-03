import B3.GrowingTrace

/-! Every finite Boolean acquisition history has an actual causal realization.
The public policy is ONE formula for all stages. Arbitrary supplied answers
are a World, not an assertion that they are computable or known before release. -/
namespace B3.AcquiredPrefixes
open Access Growing Acquisition

def key (i : Nat) : Key := ⟨i,1⟩
def environment : Environment where
  catalogue := fun k => if k.version = 1 then some ⟨0,k.source,true,true⟩ else none
  permissions := [0]
def world (answers : Nat → Bool) : World := fun k => some (answers k.source)

def usedBefore : Nat → Used
  | 0 => []
  | n+1 => key n :: usedBefore n

theorem previous_key_lt (n : Nat) (k : Key) (h : k ∈ usedBefore n) : k.source < n := by
  induction n with
  | zero => simp [usedBefore] at h
  | succ n ih =>
    have hh : k = key n ∨ k ∈ usedBefore n := by simpa [usedBefore] using h
    rcases hh with hk | ht
    · subst k; simp [key]
    · exact Nat.lt_succ_of_lt (ih ht)

theorem next_key_fresh (n : Nat) : key n ∉ usedBefore n := by
  intro h
  have hn := previous_key_lt n (key n) h
  simpa [key] using hn

theorem released_answer (f : Nat → Bool) (n : Nat) :
    gateway environment (world f) n (usedBefore n) (key n) = .ok (f n) := by
  have hf := next_key_fresh n
  have hf' : ({ source := n, version := 1 } : Key) ∉ usedBefore n := by
    simpa [key] using hf
  simp [gateway,gate,environment,world,key,hf']

def buffer (f : Nat → Bool) : Nat → Buffer
  | 0 => []
  | n+1 => f n :: buffer f n

def vector (f : Nat → Bool) : (n : Nat) → Ports.Vec n
  | 0 => .nil
  | n+1 => .snoc (vector f n) (f n)

theorem buffer_length (f : Nat → Bool) (n : Nat) : (buffer f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buffer,ih]

theorem encode_vector (f : Nat → Bool) (n : Nat) : encode (vector f n) = buffer f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vector,encode,buffer,ih]

theorem read_vector (f : Nat → Bool) (n : Nat) (i : Fin n) :
    Ports.read (vector f n) i = f i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · simpa [vector,Ports.read,h] using ih ⟨i.val,h⟩
    · have hi : i.val=n := by have := i.isLt; omega
      simp [vector,Ports.read,h,hi]

def requests (start : Nat) : Nat → List Event
  | 0 => []
  | count+1 => .install start (key start) :: requests (start+1) count

theorem B3_T3_all_acquisition_prefixes (f : Nat → Bool) (start count : Nat)
    (s : Online.Session Unit Buffer Output)
    (hs : s.state = buffer f start) (hu : s.used = usedBefore start)
    (hn : s.stop = none) :
    let r := Online.execute environment (world f) hostCode start s (requests start count)
    r.state = buffer f (start+count) ∧ r.used = usedBefore (start+count) ∧ r.stop = none := by
  induction count generalizing start s with
  | zero => simpa [requests,Online.execute] using And.intro hs (And.intro hu hn)
  | succ count ih =>
    let next := Online.advance environment (world f) start hostCode (.install start (key start)) s
    have h1 : next.state = buffer f (start+1) := by
      cases hb : f start <;> simp [next,Online.advance,hn,hostCode,program,hs,hu,scan_eq,buffer_length,
        eval,released_answer,Result.prepend,buffer,hb]
    have h2 : next.used = usedBefore (start+1) := by
      cases hb : f start <;> simp [next,Online.advance,hn,hostCode,program,hs,hu,scan_eq,buffer_length,
        eval,released_answer,Result.prepend,usedBefore,hb]
    have h3 : next.stop = none := by
      cases hb : f start <;> simp [next,Online.advance,hn,hostCode,program,hs,hu,scan_eq,buffer_length,
        eval,released_answer,Result.prepend,hb]
    have hit := ih (start+1) next h1 h2 h3
    simpa [requests,Online.execute,next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit

end B3.AcquiredPrefixes
