import B2.Representation.Vector

/-! The physical byte alphabet is modelled as Nat values; the decoder accepts
only 0 and 1, each of which is an actual byte. Python writes these exact bytes,
not text digits. No bounded-word integer overflow is assumed. -/
namespace B2.Stored.Wire

inductive ByteIssue where
  | invalidByte
  | unterminated
  deriving DecidableEq, Repr

def ones : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: ones n

def encode : List Nat → List Nat
  | [] => []
  | n :: ns => ones n ++ 0 :: encode ns

def scan : Nat → List Nat → Except ByteIssue (List Nat)
  | acc, [] => if acc = 0 then .ok [] else .error .unterminated
  | acc, 0 :: bs => (scan 0 bs).map (List.cons acc)
  | acc, 1 :: bs => scan (acc + 1) bs
  | _, _ :: _ => .error .invalidByte

def decode (bs : List Nat) : Except ByteIssue (List Nat) := scan 0 bs

theorem scan_block (n acc : Nat) (rest : List Nat) :
    scan acc (ones n ++ 0 :: rest) = (scan 0 rest).map (List.cons (acc + n)) := by
  induction n generalizing acc with
  | zero => simp [ones, scan]
  | succ n ih => simpa [ones, scan, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (acc + 1)

@[simp] theorem decode_encode (ns : List Nat) : decode (encode ns) = .ok ns := by
  induction ns with
  | nil => simp [decode, encode, scan]
  | cons n ns ih =>
    change scan 0 (ones n ++ 0 :: encode ns) = _
    rw [scan_block]
    simpa [decode] using congrArg (fun r => r.map (List.cons n)) ih

theorem ones_add (a b : Nat) : ones (a + b) = ones a ++ ones b := by
  induction a <;> simp_all [ones, Nat.succ_add]

theorem scan_sound (bs : List Nat) (acc : Nat) (ns : List Nat)
    (h : scan acc bs = .ok ns) : ones acc ++ bs = encode ns := by
  induction bs generalizing acc ns with
  | nil =>
    by_cases hz : acc = 0
    · subst acc
      have hn : ns = [] := by simpa [scan] using h.symm
      subst ns
      rfl
    · simp [scan, hz] at h
  | cons b bs ih =>
    cases b with
    | zero =>
      cases hr : scan 0 bs with
      | error e => simp [scan, hr] at h; contradiction
      | ok tail =>
        have ho : (@Except.ok ByteIssue (List Nat) (acc :: tail)) = .ok ns := by
          simpa only [scan, hr, Except.map] using h
        have hn : acc :: tail = ns := Except.ok.inj ho
        subst ns
        have hb : bs = encode tail := by simpa [ones] using ih 0 tail hr
        simp [encode, hb]
    | succ b =>
      cases b with
      | zero =>
        have e := ih (acc + 1) ns h
        calc
          ones acc ++ 1 :: bs = (ones acc ++ [1]) ++ bs := by simp [List.append_assoc]
          _ = ones (acc + 1) ++ bs := by rw [ones_add]; rfl
          _ = encode ns := e
      | succ b => simp [scan] at h

theorem encode_decode {bs ns : List Nat} (h : decode bs = .ok ns) : encode ns = bs := by
  simpa [decode, ones] using (scan_sound bs 0 ns h).symm

theorem encode_injective {xs ys : List Nat} (h : encode xs = encode ys) : xs = ys := by
  have := congrArg decode h
  simpa using this

@[simp] theorem length_ones (n : Nat) : (ones n).length = n := by
  induction n <;> simp_all [ones]

def byteSize : List Nat → Nat
  | [] => 0
  | n :: ns => n + 1 + byteSize ns

@[simp] theorem length_encode (ns : List Nat) : (encode ns).length = byteSize ns := by
  induction ns <;> simp_all [encode, byteSize, Nat.add_assoc, Nat.add_comm]

/-- Instrumented scanner: one visit per consumed input byte. -/
def scanCount : Nat → List Nat → Except ByteIssue (List Nat) × Nat
  | acc, [] => (if acc = 0 then .ok [] else .error .unterminated, 0)
  | acc, 0 :: bs =>
      let r := scanCount 0 bs
      (r.1.map (List.cons acc), r.2 + 1)
  | acc, 1 :: bs =>
      let r := scanCount (acc + 1) bs
      (r.1, r.2 + 1)
  | _, _ :: _ => (.error .invalidByte, 1)

theorem scanCount_value (acc : Nat) (bs : List Nat) : (scanCount acc bs).1 = scan acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => cases b with
    | zero => simp [scanCount, scan, ih]
    | succ b => cases b <;> simp [scanCount, scan, ih]

theorem scanCount_success {acc : Nat} {bs ns : List Nat}
    (h : scan acc bs = .ok ns) : (scanCount acc bs).2 = bs.length := by
  induction bs generalizing acc ns with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | zero =>
      cases hr : scan 0 bs with
      | error e => simp [scan, hr] at h; contradiction
      | ok tail => simp [scanCount, ih hr]
    | succ b =>
      cases b with
      | zero => simpa [scanCount] using ih h
      | succ b => simp [scan] at h

end B2.Stored.Wire
