import B2.System
import B2.Representation.Vector
import B2.Representation.Bytes
import B2.Representation.Coordinates

/-! Actual finite stored data, serialization, and checked decoding. Command and
readout order belongs to the signature. The specification is consulted only by
`tabulate`, never by the runtime lookup. Source comparisons: P14 RG_T3_normal
and P11 actual ProgramDenotation; see PHASE_02_CITATIONS.md. -/
namespace B2.Stored

/-- Zero denotes semantic undefinedness, never a failed parser. -/
def tag {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some x => x.val + 1

theorem tag_bound {n : Nat} (x : Option (Fin n)) : tag x ≤ n := by
  cases x with
  | none => simp [tag]
  | some x => have := x.isLt; simp [tag]; omega

def untag {n : Nat} (v : Nat) (h : v ≤ n) : Option (Fin n) :=
  if hz : v = 0 then none else some ⟨v - 1, by omega⟩

@[simp] theorem untag_tag {n : Nat} (x : Option (Fin n)) :
    untag (tag x) (tag_bound x) = x := by
  cases x with
  | none => simp [tag, untag]
  | some x => simp [tag, untag]

def Bounded (σ : Signature) {n : Nat}
    (steps : V (V Nat n) σ.commands) (reads : V (V Nat n) σ.observations) : Prop :=
  (∀ a x, (steps.get a).get x ≤ n) ∧
  (∀ i x, (reads.get i).get x < σ.width i)

instance boundedDecidable (σ : Signature) {n : Nat}
    (steps : V (V Nat n) σ.commands) (reads : V (V Nat n) σ.observations) :
    Decidable (Bounded σ steps reads) := by
  unfold Bounded
  infer_instance

structure Table (σ : Signature) (n : Nat) where
  steps : V (V Nat n) σ.commands
  reads : V (V Nat n) σ.observations
  bounded : Bounded σ steps reads

def Table.system {σ : Signature} {n : Nat} (t : Table σ n) : System σ (Fin n) where
  step := fun a x => untag ((t.steps.get a).get x) (t.bounded.1 a x)
  read := fun i x => ⟨(t.reads.get i).get x, t.bounded.2 i x⟩

structure Data (σ : Signature) where
  states : Nat
  table : Table σ states

def Data.presentation {σ : Signature} (d : Data σ) : Presentation σ :=
  ⟨d.states, d.table.system⟩

def tabulate {σ : Signature} {n : Nat} (S : System σ (Fin n)) : Table σ n where
  steps := V.tabulate σ.commands (fun a => V.tabulate n (fun x => tag (S.step a x)))
  reads := V.tabulate σ.observations (fun i => V.tabulate n (fun x => (S.read i x).val))
  bounded := by
    constructor
    · intro a x; simpa using tag_bound (S.step a x)
    · intro i x; simpa using (S.read i x).isLt

@[simp] theorem tabulate_step {σ : Signature} {n : Nat} (S : System σ (Fin n))
    (a : σ.Command) (x : Fin n) : (tabulate S).system.step a x = S.step a x := by
  simp [tabulate, Table.system]

@[simp] theorem tabulate_read {σ : Signature} {n : Nat} (S : System σ (Fin n))
    (i : σ.Observation) (x : Fin n) : (tabulate S).system.read i x = S.read i x := by
  apply Fin.ext
  simp [tabulate, Table.system]

theorem tabulate_system {σ : Signature} {n : Nat} (S : System σ (Fin n)) :
    (tabulate S).system = S := by
  have hs : (tabulate S).system.step = S.step := funext (fun a => funext (tabulate_step S a))
  have hr : (tabulate S).system.read = S.read := funext (fun i => funext (tabulate_read S i))
  cases he : (tabulate S).system with
  | mk fs rs =>
    cases S with
    | mk f r =>
      simp only [he] at hs hr
      cases hs
      cases hr
      rfl

inductive DecodeIssue where
  | malformedBytes (issue : Wire.ByteIssue)
  | truncatedHeader
  | badHeader
  | wrongSignature
  | truncatedBody
  | trailingTokens
  | wrongReadoutSorts
  | illTypedCells
  deriving DecidableEq, Repr

def widths (σ : Signature) : V Nat σ.observations := V.tabulate σ.observations σ.width

def encodeTokens {σ : Signature} (d : Data σ) : List Nat :=
  [2, 1, d.states, σ.commands, σ.observations] ++
  (widths σ).toList ++ d.table.steps.flatten ++ d.table.reads.flatten

/-- Checks the entire payload and its finite sorts, including zero-width sorts. -/
def decodeBody (σ : Signature) (n : Nat) (body : List Nat) : Except DecodeIssue (Table σ n) :=
  match V.parse σ.observations body with
  | none => .error .truncatedBody
  | some (ws, tail) =>
    if ws ≠ widths σ then .error .wrongReadoutSorts else
    match V.parseRows σ.commands n tail with
    | none => .error .truncatedBody
    | some (steps, rest) =>
      match V.parseRows σ.observations n rest with
      | none => .error .truncatedBody
      | some (reads, suffix) =>
        if suffix ≠ [] then .error .trailingTokens else
        if h : Bounded σ steps reads then .ok ⟨steps, reads, h⟩
        else .error .illTypedCells

def decodeTokens (σ : Signature) : List Nat → Except DecodeIssue (Data σ)
  | magic :: version :: n :: m :: k :: body =>
    if magic ≠ 2 ∨ version ≠ 1 then .error .badHeader else
    if m ≠ σ.commands ∨ k ≠ σ.observations then .error .wrongSignature else
    (decodeBody σ n body).map (fun table => ⟨n, table⟩)
  | _ => .error .truncatedHeader

@[simp] theorem decodeBody_encode {σ : Signature} {n : Nat} (t : Table σ n) :
    decodeBody σ n ((widths σ).toList ++ t.steps.flatten ++ t.reads.flatten) = .ok t := by
  have hb := t.bounded
  simp [decodeBody, List.append_assoc, hb]

@[simp] theorem decodeTokens_encode {σ : Signature} (d : Data σ) :
    decodeTokens σ (encodeTokens d) = .ok d := by
  cases d with
  | mk n t =>
    simp only [encodeTokens, decodeTokens, List.cons_append, List.nil_append]
    rw [decodeBody_encode]
    simp [Except.map]

/-- Successful parsing has consumed exactly this table, not a prefix of a tape. -/
theorem decodeBody_sound {σ : Signature} {n : Nat} {body : List Nat} {t : Table σ n}
    (h : decodeBody σ n body = .ok t) :
    body = (widths σ).toList ++ t.steps.flatten ++ t.reads.flatten := by
  unfold decodeBody at h
  cases hw : V.parse σ.observations body with
  | none => simp [hw] at h
  | some p =>
    rcases p with ⟨ws, tail⟩
    simp only [hw] at h
    split at h
    · contradiction
    · rename_i heq
      have hw' : ws = widths σ := by simpa using heq
      subst ws
      cases hs : V.parseRows σ.commands n tail with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨steps, rest⟩
        simp only [hs] at h
        cases hr : V.parseRows σ.observations n rest with
        | none => simp [hr] at h
        | some p =>
          rcases p with ⟨reads, suffix⟩
          simp only [hr] at h
          split at h
          · contradiction
          · rename_i hempty
            have hempty' : suffix = [] := by simpa using hempty
            subst suffix
            split at h
            · cases h
              rw [V.parse_sound hw, V.parseRows_sound hs, V.parseRows_sound hr]
              simp [List.append_assoc]
            · contradiction

/-- The accepted language is canonical; syntax that decodes re-encodes exactly. -/
theorem decodeTokens_sound {σ : Signature} {words : List Nat} {d : Data σ}
    (h : decodeTokens σ words = .ok d) : encodeTokens d = words := by
  cases words with
  | nil => simp [decodeTokens] at h
  | cons magic words => cases words with
    | nil => simp [decodeTokens] at h
    | cons version words => cases words with
      | nil => simp [decodeTokens] at h
      | cons n words => cases words with
        | nil => simp [decodeTokens] at h
        | cons m words => cases words with
          | nil => simp [decodeTokens] at h
          | cons k body =>
            simp only [decodeTokens] at h
            split at h
            · contradiction
            · rename_i hh
              have hm : magic = 2 := by omega
              have hv : version = 1 := by omega
              subst magic; subst version
              split at h
              · contradiction
              · rename_i hi
                have hc : m = σ.commands := by omega
                have ho : k = σ.observations := by omega
                subst m; subst k
                cases hd : decodeBody σ n body with
                | error e => simp only [hd, Except.map] at h; contradiction
                | ok t =>
                  have ho : (@Except.ok DecodeIssue (Data σ) ⟨n,t⟩) = .ok d := by
                    simpa only [hd, Except.map] using h
                  have he : (⟨n,t⟩ : Data σ) = d := Except.ok.inj ho
                  cases he
                  rw [decodeBody_sound hd]
                  rfl

def encode {σ : Signature} (d : Data σ) : List Nat := Wire.encode (encodeTokens d)

def decode (σ : Signature) (bytes : List Nat) : Except DecodeIssue (Data σ) :=
  match Wire.decode bytes with
  | .error e => .error (.malformedBytes e)
  | .ok words => decodeTokens σ words

@[simp] theorem B2_T3_roundtrip {σ : Signature} (d : Data σ) : decode σ (encode d) = .ok d := by
  simp [encode, decode]

theorem B2_T3_canonical {σ : Signature} {bytes : List Nat} {d : Data σ}
    (h : decode σ bytes = .ok d) : encode d = bytes := by
  unfold decode at h
  cases hb : Wire.decode bytes with
  | error e => simp [hb] at h
  | ok words =>
    simp only [hb] at h
    rw [encode, decodeTokens_sound h]
    exact Wire.encode_decode hb

theorem encode_injective {σ : Signature} {a b : Data σ} (h : encode a = encode b) : a = b := by
  have h' := congrArg (decode σ) h
  simpa using h'

def reify {σ : Signature} (P : Presentation σ) : List Nat := encode ⟨P.states, tabulate P.system⟩

def readPresentation (σ : Signature) (bytes : List Nat) : Except DecodeIssue (Presentation σ) :=
  (decode σ bytes).map Data.presentation

/-- Exact recovery of the admitted Fin-indexed presentation, not seed axioms or
an arbitrary original carrier's name/history. -/
theorem B2_T3_presentation {σ : Signature} (P : Presentation σ) :
    readPresentation σ (reify P) = .ok P := by
  cases P with
  | mk n S =>
    unfold readPresentation reify
    rw [B2_T3_roundtrip]
    simp only [Except.map]
    congr 1
    change Data.presentation ⟨n, tabulate S⟩ = ⟨n, S⟩
    unfold Data.presentation
    rw [tabulate_system]

@[simp] theorem token_count {σ : Signature} (d : Data σ) :
    (encodeTokens d).length = 5 + σ.observations + d.states * (σ.commands + σ.observations) := by
  simp [encodeTokens, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]
  omega

end B2.Stored
