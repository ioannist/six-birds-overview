import B3.UniformObstruction

/-! Concrete bridge to the UNCHANGED Phase 2 acquired host. The complete
boundary includes the Used account and clock. The journal is write-only.
This is not a second implementation or a Phase 4 representation transport. -/
namespace B3.Capacity.GrowingInstance
open Access Growing Acquisition Residual Codec

def putKey (k : Key) := unary k.source ++ unary k.version

def putKeys : Used → List Bool
  | [] => []
  | k::ks => putKey k ++ putKeys ks

def getKeys : Nat → List Bool → Option (Used × List Bool)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (s,r1) ← getNat xs
    let (v,r2) ← getNat r1
    let (ks,r3) ← getKeys n r2
    some (⟨s,v⟩::ks,r3)

theorem keys_roundtrip (u : Used) (tail : List Bool) :
    getKeys u.length (putKeys u ++ tail) = some (u,tail) := by
  induction u with
  | nil => rfl
  | cons k ks ih =>
    simp [putKeys,putKey,getKeys,List.append_assoc,getNat_unary,ih]

def control (u : Used) (t : Nat) := unary t ++ unary u.length ++ putKeys u

def store (c : Config Buffer) : Image := (control c.2.1 c.2.2,c.1,[],[],[],[])

def load (v : Image) : Option (Config Buffer) := do
  if v.2.2.1 ≠ [] ∨ v.2.2.2.1 ≠ [] ∨ v.2.2.2.2.1 ≠ [] ∨ v.2.2.2.2.2 ≠ [] then none
  else
    let (t,r1) ← getNat v.1
    let (k,r2) ← getNat r1
    let (u,r3) ← getKeys k r2
    if r3 = [] then some (v.2.1,u,t) else none

theorem complete_boundary_roundtrip (c : Config Buffer) : load (store c) = some c := by
  rcases c with ⟨xs,u,t⟩
  have hk : getKeys u.length (putKeys u) = some (u,[]) := by
    simpa using keys_roundtrip u []
  simp [load,store,control,List.append_assoc,getNat_unary,hk]

def candidate (n : Nat) : ReadCandidate n Buffer where
  program := Growing.program
  endpoint := fun x => (Acquisition.encode x,AcquiredPrefixes.usedBefore n,n)

theorem key_member (n : Nat) (i : Fin n) :
    AcquiredPrefixes.key i.val ∈ AcquiredPrefixes.usedBefore n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · exact List.mem_cons_of_mem _ (ih ⟨i.val,h⟩)
    · have he : i.val = n := by have := i.isLt; omega
      simp [AcquiredPrefixes.usedBefore,he]

theorem candidate_onepass (n : Nat) : OnePass (candidate n) :=
  fun _ i => key_member n i

theorem candidate_reads (n : Nat) : ReadFaithful (candidate n) := by
  intro x i
  have hi := i.isLt
  simp [candidate,run,gatedStep,Growing.program,scan_eq,Acquisition.encode_length,hi,
    encoded_read x i,eval]

def representation (n : Nat) : Representation (candidate n) where
  store := store
  load := load
  roundtrip := fun x => complete_boundary_roundtrip _

theorem source_vector (x : Ports.Vec n) :
    AcquiredPrefixes.vector (answers x) n = x := by
  apply Predictive.vector_ext
  intro i
  rw [AcquiredPrefixes.read_vector]
  simp [answers,i.isLt]

/-- Endpoint is produced by the actual causal fixed-code acquisition run,
not chosen from an unexecuted future-dependent table. -/
theorem B3_T5_actual_endpoint (x : Ports.Vec n) :
    let s := Online.start () ([] : Buffer) [] []
    let r := Online.execute AcquiredPrefixes.environment (worldOf x)
      hostCode 0 s (AcquiredPrefixes.requests 0 n)
    r.state = ((candidate n).endpoint x).1 ∧
    r.used = ((candidate n).endpoint x).2.1 ∧ r.stop = none := by
  have h := AcquiredPrefixes.B3_T3_all_acquisition_prefixes (answers x) 0 n
    (Online.start () ([] : Buffer) [] []) rfl rfl rfl
  have hv := congrArg Acquisition.encode (source_vector x)
  rw [AcquiredPrefixes.encode_vector] at hv
  simpa [candidate,worldOf,Online.start,hv] using h

theorem boundary_working_width (x : Ports.Vec n) :
    ((representation n).store ((candidate n).endpoint x)).2.1.length = n :=
  Acquisition.encode_length x

/-- No re-query is hidden in the fixed buffer read; the finite Program is pure. -/
theorem read_source_free (x : Ports.Vec n) (i : Fin n) :
    maxQueries (Growing.program (Acquisition.encode x) (.read n i.val)) = 0 := by
  simp [Growing.program,scan_eq,Acquisition.encode_length,i.isLt,encoded_read x i,maxQueries]

end B3.Capacity.GrowingInstance
