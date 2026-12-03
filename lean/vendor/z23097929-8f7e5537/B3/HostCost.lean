import B3.Acquisition
import Lean.Elab.Tactic.Omega

/-! Costs of the ACTUAL newest-first scan/read/rebuild program. Source service
attempts are a distinct coordinate. No CPU or bit-complexity bound is asserted. -/
namespace B3.GrowingCost
open Access Growing Acquisition

/-- All prepared branch allocations are charged, including both install heads.
Gate refusal does not undo work already spent on program construction. -/
def cells (xs : Buffer) (e : Event) : Nat :=
  let n := xs.length
  if e.stage ≠ n then n else
    match e with
    | .install _ _ => n+2
    | .read _ i => if i<n then n + visits xs (n-1-i) else n
    | .flip _ i => if i<n then n + visits xs (n-1-i) + writes xs (n-1-i) else n

theorem read_charge (xs : Buffer) (i : Nat) (h : i < xs.length) :
    cells xs (.read xs.length i) = 2*xs.length-i := by
  have hj : xs.length-1-i < xs.length := by omega
  simp [cells, Event.stage, h, visits_eq xs _ hj]
  omega

theorem flip_charge (xs : Buffer) (i : Nat) (h : i < xs.length) :
    cells xs (.flip xs.length i) = xs.length + 2*(xs.length-i) := by
  have hj : xs.length-1-i < xs.length := by omega
  simp [cells, Event.stage, h, visits_eq xs _ hj, writes_eq xs _ hj]
  omega

theorem install_charge (xs : Buffer) (k : Key) :
    cells xs (.install xs.length k) = xs.length+2 := by simp [cells,Event.stage]

theorem cell_bound (xs : Buffer) (e : Event) : cells xs e ≤ 3*xs.length+2 := by
  by_cases hs : e.stage ≠ xs.length
  · simp [cells, hs]; omega
  · cases e with
    | install n k => simp [cells,hs]; omega
    | read n i =>
      by_cases hi : i<xs.length
      · have hj : xs.length-1-i<xs.length := by omega
        simp [cells,hs,hi,visits_eq xs _ hj]; omega
      · simp [cells,hs,hi]; omega
    | flip n i =>
      by_cases hi : i<xs.length
      · have hj : xs.length-1-i<xs.length := by omega
        simp [cells,hs,hi,visits_eq xs _ hj,writes_eq xs _ hj]; omega
      · simp [cells,hs,hi]; omega

/-- Either no source result is consumed, or exactly one is consumed and exactly
one port is installed. In particular ordinary reads never replay a source. -/
theorem advance_balance (env : Environment) (w : World) (t : Nat) (e : Event)
    (s : Online.Session Unit Buffer Output) :
    (Online.advance env w t hostCode e s).state.length + s.used.length =
      s.state.length + (Online.advance env w t hostCode e s).used.length := by
  cases hf : s.stop with
  | some f => simp [Online.advance,hf]
  | none =>
    cases e with
    | install n k =>
      by_cases hn : n = s.state.length
      · cases hg : gateway env w t s.used k with
        | error f => simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval,hg]
        | ok b => cases b <;> simp [Online.advance,hf,hostCode,program,scan_eq,hn,
            eval,hg,Result.prepend,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]
    | read n i =>
      by_cases hn : n = s.state.length ∧ i<s.state.length
      · obtain ⟨b,hb⟩ := lookup_exists s.state (s.state.length-1-i) (by omega)
        simp [Online.advance,hf,hostCode,program,scan_eq,hn,hb,eval]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]
    | flip n i =>
      by_cases hn : n = s.state.length ∧ i<s.state.length
      · obtain ⟨ys,hy,hl⟩ := update_exists_length s.state (s.state.length-1-i) (by omega)
        simp [Online.advance,hf,hostCode,program,scan_eq,hn,hy,hl,eval]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]

theorem advance_size (env : Environment) (w : World) (t : Nat) (e : Event)
    (s : Online.Session Unit Buffer Output) :
    (Online.advance env w t hostCode e s).state.length ≤ s.state.length+1 := by
  cases hf : s.stop with
  | some f => simp [Online.advance,hf]
  | none =>
    cases e with
    | install n k =>
      by_cases hn : n = s.state.length
      · cases hg : gateway env w t s.used k with
        | error f => simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval,hg]
        | ok b => cases b <;> simp [Online.advance,hf,hostCode,program,scan_eq,hn,
            eval,hg,Result.prepend]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]
    | read n i =>
      by_cases hn : n = s.state.length ∧ i<s.state.length
      · obtain ⟨b,hb⟩ := lookup_exists s.state (s.state.length-1-i) (by omega)
        simp [Online.advance,hf,hostCode,program,scan_eq,hn,hb,eval]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]
    | flip n i =>
      by_cases hn : n = s.state.length ∧ i<s.state.length
      · obtain ⟨ys,hy,hl⟩ := update_exists_length s.state (s.state.length-1-i) (by omega)
        simp [Online.advance,hf,hostCode,program,scan_eq,hn,hy,hl,eval]
      · simp [Online.advance,hf,hostCode,program,scan_eq,hn,eval]

theorem B3_T3_acquisition_balance (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    (Online.execute env w hostCode t s es).state.length + s.used.length =
      s.state.length + (Online.execute env w hostCode t s es).used.length := by
  induction es generalizing t s with
  | nil => rfl
  | cons e es ih =>
    have h1 := advance_balance env w t e s
    have h2 := ih (t+1) (Online.advance env w t hostCode e s)
    simp only [Online.execute]
    omega

theorem B3_T3_stage_bound (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    (Online.execute env w hostCode t s es).state.length ≤ s.state.length+es.length := by
  induction es generalizing t s with
  | nil => simp [Online.execute]
  | cons e es ih =>
    have h1 := advance_size env w t e s
    have h2 := ih (t+1) (Online.advance env w t hostCode e s)
    simp only [Online.execute,List.length_cons]
    omega

/-- Actual charges, one for each reached event; no charge for an unexecuted suffix. -/
def charges (env : Environment) (w : World) :
    Nat → Online.Session Unit Buffer Output → List Event → List Nat
  | _, _, [] => []
  | t, s, e::es => match s.stop with
    | some _ => []
    | none => cells s.state e :: charges env w (t+1)
        (Online.advance env w t hostCode e s) es

theorem sum_bound (env : Environment) (w : World) (t B : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event)
    (h : s.state.length+es.length ≤ B) :
    (charges env w t s es).sum ≤ es.length*(3*B+2) := by
  induction es generalizing t s with
  | nil => simp [charges]
  | cons e es ih =>
    have hg := advance_size env w t e s
    have hb : (Online.advance env w t hostCode e s).state.length+es.length ≤ B := by
      simp only [List.length_cons] at h; omega
    have hc := cell_bound s.state e
    have hi := ih (t+1) (Online.advance env w t hostCode e s) hb
    cases hf : s.stop with
    | some f => simp [charges,hf]
    | none =>
      simp only [charges,hf,List.sum_cons,List.length_cons,Nat.succ_mul]
      have hn : s.state.length ≤ B := by omega
      have hcB : cells s.state e ≤ 3*B+2 := by omega
      have hform : 3*B+2 = B+(B+B)+2 := by omega
      rw [hform] at hcB hi
      simpa [Nat.add_comm] using Nat.add_le_add hi hcB

theorem B3_T3_work (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    (charges env w t s es).sum ≤ es.length*(3*(s.state.length+es.length)+2) :=
  sum_bound env w t _ s es (Nat.le_refl _)

/-- Audit/telemetry bits are NOT given to the host. These are encodings of the
live abstract cell machine; they are not a claim about Lean or Python heap use. -/
def natBits (n : Nat) : List Bool := List.replicate n true ++ [false]
def bufferBits (xs : Buffer) : List Bool := natBits xs.length ++ xs

theorem buffer_bits_length (xs : Buffer) : (bufferBits xs).length = 2*xs.length+1 := by
  simp [bufferBits,natBits,List.length_append,List.length_replicate]; omega

def keyBits (k : Key) := natBits k.source ++ natBits k.version

def usedBits (u : Used) := natBits u.length ++ (u.flatMap keyBits)

theorem nat_bits_length (n : Nat) : (natBits n).length = n+1 := by simp [natBits]

theorem keys_bound (u : Used) (M : Nat)
    (h : ∀ k ∈ u, k.source ≤ M ∧ k.version ≤ M) :
    (u.flatMap keyBits).length ≤ u.length*(2*M+2) := by
  induction u with
  | nil => simp
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht : ∀ k ∈ ks, k.source ≤ M ∧ k.version ≤ M := by
      intro k hm; exact h k (by simp [hm])
    have hi := ih ht
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [keyBits,List.length_append,nat_bits_length]
    have hkB : (k.source+1) + (k.version+1) ≤ 2*M+2 := by omega
    have hform : 2*M+2 = M+M+2 := by omega
    rw [hform] at hkB hi
    simpa [Nat.add_comm] using Nat.add_le_add hi hkB

theorem used_bits_bound (u : Used) (M : Nat)
    (h : ∀ k ∈ u, k.source ≤ M ∧ k.version ≤ M) :
    (usedBits u).length ≤ u.length*(2*M+3)+1 := by
  have hk := keys_bound u M h
  simp only [usedBits,List.length_append,nat_bits_length]
  have he : u.length*(2*M+3) = u.length*(2*M+2)+u.length := by
    rw [show 2*M+3=(2*M+2)+1 by omega,Nat.mul_add,Nat.mul_one]
  rw [he]; omega

/-- Explicit upper-bound storage model for a single event. Three serializable
buffer slots overcount shared tails. The fixed register bank has 32 naturals.
The dossier supplies the concrete scan/read/rebuild allocation to these slots. -/
def frameBits (a b c : Buffer) (registers : List Nat) (u : Used) :=
  bufferBits a ++ bufferBits b ++ bufferBits c ++
    registers.flatMap natBits ++ usedBits u

theorem registers_bound (rs : List Nat) (M : Nat) (h : ∀ x ∈ rs, x ≤ M) :
    (rs.flatMap natBits).length ≤ rs.length*(M+1) := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y ≤ M := by intro y hy; exact h y (by simp [hy])
    have hi := ih ht
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,nat_bits_length]
    omega

theorem frame_bound (a b c : Buffer) (rs : List Nat) (u : Used)
    (n M : Nat) (hl : a.length+b.length+c.length ≤ 3*n+2)
    (hr : rs.length ≤ 32) (hm : ∀ x ∈ rs, x ≤ M)
    (hk : ∀ k ∈ u, k.source ≤ M ∧ k.version ≤ M) :
    (frameBits a b c rs u).length ≤ 6*n+8+32*(M+1)+u.length*(2*M+3) := by
  have hb := used_bits_bound u M hk
  have ht := registers_bound rs M hm
  have hh := Nat.mul_le_mul_right (M+1) hr
  simp only [frameBits,List.length_append,buffer_bits_length]
  omega

theorem install_workspace (xs : Buffer) :
    xs.length + (false::xs).length + (true::xs).length = 3*xs.length+2 := by
  simp; omega

theorem flip_workspace (xs : Buffer) (i : Nat) (h : i<xs.length) :
    xs.length + (xs.length-1-i) + xs.length ≤ 3*xs.length+2 := by omega

end B3.GrowingCost
