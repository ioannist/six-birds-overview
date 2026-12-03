import EffectiveReceipts.Encoding.Records
import EffectiveReceipts.Oracle.Code
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Canonical numeral encodings; the original tag and square-pair conventions
are unchanged. Bounded parsers are total syntax decisions, not halting tests. -/
namespace EffectiveReceipts.OracleCode

theorem encode_positive (p : Code) : 0 < p.encode := by
  cases p <;> simp [Code.encode]

theorem size_le_encode (p : Code) : p.size ≤ p.encode := by
  induction p with
  | zero | succ | left | right | ask => simp [Code.size, Code.encode, Nat.pair]
  | pair f g hf hg | comp f g hf hg | prec f g hf hg =>
      have h := Nat.add_le_pair f.encode g.encode
      have h5 := Nat.right_le_pair 5 (Nat.pair f.encode g.encode)
      have h6 := Nat.right_le_pair 6 (Nat.pair f.encode g.encode)
      have h7 := Nat.right_le_pair 7 (Nat.pair f.encode g.encode)
      simp_all [Code.size, Code.encode]
      omega
  | mu f hf =>
      have := Nat.right_le_pair 8 f.encode
      simp [Code.size, Code.encode]
      omega

/-- Parser fuel bounded by tree size; unused parser fuel does not change output. -/
theorem decodeFuel_encode (p : Code) : ∀ n, p.size ≤ n →
    decodeFuel n p.encode = some p := by
  induction p with
  | zero =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          rw [show Code.zero.encode = 1 + Nat.pair 0 0 by rfl,
            Nat.one_add, decodeFuel.eq_3]
          simp
  | succ =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          rw [show Code.succ.encode = 1 + Nat.pair 1 0 by rfl,
            Nat.one_add, decodeFuel.eq_3]
          simp
  | left =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          rw [show Code.left.encode = 1 + Nat.pair 2 0 by rfl,
            Nat.one_add, decodeFuel.eq_3]
          simp
  | right =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          rw [show Code.right.encode = 1 + Nat.pair 3 0 by rfl,
            Nat.one_add, decodeFuel.eq_3]
          simp
  | ask =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          rw [show Code.ask.encode = 1 + Nat.pair 4 0 by rfl,
            Nat.one_add, decodeFuel.eq_3]
          simp
  | pair f g hf hg | comp f g hf hg | prec f g hf hg =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          have hfn : f.size ≤ n := by simp [Code.size] at hn; omega
          have hgn : g.size ≤ n := by simp [Code.size] at hn; omega
          rw [Code.encode, Nat.one_add, decodeFuel.eq_3]
          simp [hf n hfn, hg n hgn]
  | mu f hf =>
      intro n hn
      cases n with
      | zero => simp [Code.size] at hn
      | succ n =>
          have hfn : f.size ≤ n := by simp [Code.size] at hn; omega
          rw [Code.encode, Nat.one_add, decodeFuel.eq_3]
          simp [hf n hfn]

theorem encode_decode (p : Code) : decode p.encode = some p :=
  decodeFuel_encode p p.encode (size_le_encode p)

theorem decodeFuel_sound {n e : Nat} {p : Code} (h : decodeFuel n e=some p) : p.encode=e := by
  induction n generalizing e p with
  | zero => simp [decodeFuel] at h
  | succ n ih =>
      cases e with
      | zero => simp [decodeFuel] at h
      | succ e =>
          let tag := (Nat.unpair e).1
          let payload := (Nat.unpair e).2
          have he : Nat.pair tag payload = e := Nat.pair_unpair e
          rw [←he] at h ⊢
          rw [decodeFuel.eq_3] at h
          simp only [Nat.unpair_pair] at h
          by_cases ht : tag≤8
          · interval_cases tag
            · simp at h
              rcases h with ⟨hzero, hp⟩
              subst p
              rw [hzero]
              simp [Code.encode, Nat.add_comm]
            · simp at h
              rcases h with ⟨hzero, hp⟩
              subst p
              rw [hzero]
              simp [Code.encode, Nat.add_comm]
            · simp at h
              rcases h with ⟨hzero, hp⟩
              subst p
              rw [hzero]
              simp [Code.encode, Nat.add_comm]
            · simp at h
              rcases h with ⟨hzero, hp⟩
              subst p
              rw [hzero]
              simp [Code.encode, Nat.add_comm]
            · simp at h
              rcases h with ⟨hzero, hp⟩
              subst p
              rw [hzero]
              simp [Code.encode, Nat.add_comm]
            · change (decodeFuel n (Nat.unpair payload).1).bind (fun f =>
                (decodeFuel n (Nat.unpair payload).2).bind (fun g =>
                  some (.pair f g))) = some p at h
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨f, hf, h⟩
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨g, hg, hp⟩
              simp at hp
              subst p
              rw [Code.encode, ih hf, ih hg, Nat.pair_unpair]
              simp [Nat.add_comm]
            · change (decodeFuel n (Nat.unpair payload).1).bind (fun f =>
                (decodeFuel n (Nat.unpair payload).2).bind (fun g =>
                  some (.comp f g))) = some p at h
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨f, hf, h⟩
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨g, hg, hp⟩
              simp at hp
              subst p
              rw [Code.encode, ih hf, ih hg, Nat.pair_unpair]
              simp [Nat.add_comm]
            · change (decodeFuel n (Nat.unpair payload).1).bind (fun f =>
                (decodeFuel n (Nat.unpair payload).2).bind (fun g =>
                  some (.prec f g))) = some p at h
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨f, hf, h⟩
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨g, hg, hp⟩
              simp at hp
              subst p
              rw [Code.encode, ih hf, ih hg, Nat.pair_unpair]
              simp [Nat.add_comm]
            · change (decodeFuel n payload).bind (fun f => some (.mu f)) = some p at h
              rw [Option.bind_eq_some_iff] at h
              rcases h with ⟨f, hf, hp⟩
              simp at hp
              subst p
              rw [Code.encode, ih hf]
              simp [Nat.add_comm]
          · have htags : tag≠0 ∧ tag≠1 ∧ tag≠2 ∧ tag≠3 ∧ tag≠4 ∧
                tag≠5 ∧ tag≠6 ∧ tag≠7 ∧ tag≠8 := by omega
            simp_all

theorem decode_sound {e : Nat} {p : Code} (h : decode e=some p) : p.encode=e :=
  decodeFuel_sound h

theorem codeOfIndex_encode (p : Code) : codeOfIndex p.encode = p := by
  simp [codeOfIndex, encode_decode]

theorem encode_injective : Function.Injective Code.encode := by
  intro p q h
  have := congrArg decode h
  simpa [encode_decode] using this

/-- Compact constants exploit the SAME frozen square pairing. They are not
new instructions. At n>=2 both components are strictly smaller. -/
def quote : (n : Nat) → Code
  | 0 => .zero
  | 1 => .comp .succ .zero
  | n + 2 => .pair (quote (Nat.unpair (n+2)).1) (quote (Nat.unpair (n+2)).2)
termination_by n => n
decreasing_by
  all_goals
    have h := Nat.unpair_add_le (n+2)
    have hp := Nat.pair_unpair (n+2)
    have hl := Nat.unpair_lt (by omega : 1 ≤ n+2)
    first | omega | (by_contra hge; simp [Nat.pair] at hp; split_ifs at hp <;> nlinarith)

end EffectiveReceipts.OracleCode

namespace EffectiveReceipts.Encoding

def listDecode : (n : Nat) → List Nat
  | 0 => []
  | n+1 => (Nat.unpair n).1 :: listDecode (Nat.unpair n).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem listDecode_listCode (xs : List Nat) : listDecode (listCode xs) = xs := by
  induction xs with
  | nil => rw [listCode, listDecode.eq_1]
  | cons a xs ih =>
      rw [listCode, Nat.one_add, listDecode.eq_2, Nat.unpair_pair, ih]

theorem listCode_listDecode (n : Nat) : listCode (listDecode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rw [listDecode.eq_1, listCode]
      | succ n =>
          rw [listDecode.eq_2, listCode,
            ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n)), Nat.pair_unpair]
          omega

theorem list_length_le_code (xs : List Nat) : xs.length ≤ listCode xs := by
  induction xs with
  | nil => simp [listCode]
  | cons a xs ih =>
      have := Nat.right_le_pair a (listCode xs)
      simp [listCode]
      omega

/-- Binary-mask decoder. Each recursive step removes the low bit. -/
def maskDecode : (n : Nat) → Finset Nat
  | 0 => ∅
  | n+1 =>
      let tail := (maskDecode ((n+1)/2)).image Nat.succ
      if (n+1)%2=1 then insert 0 tail else tail
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def maskMember (m i : Nat) : Bool := decide (m / 2^i % 2 = 1)

theorem mem_maskDecode (m i : Nat) : i ∈ maskDecode m ↔ maskMember m i = true := by
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
      cases m with
      | zero => simp [maskDecode, maskMember]
      | succ m =>
          have hd : (m+1)/2 < m+1 := Nat.div_lt_self (by omega) (by decide)
          cases i with
          | zero =>
              simp only [maskDecode]
              split_ifs <;> simp_all [maskMember, Finset.mem_image]
          | succ i =>
              have hi := ih ((m+1)/2) hd i
              simp only [maskDecode]
              split_ifs <;>
                simpa [Finset.mem_image, Nat.pow_succ, Nat.div_div_eq_div_mul,
                  Nat.mul_comm, maskMember] using hi

/-- The high-bit decomposition is used rather than assuming carry-free addition. -/
theorem finiteSetCode_maskDecode (m : Nat) : finiteSetCode (maskDecode m) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simp [maskDecode, finiteSetCode]
      | succ m =>
          have hd : (m+1)/2 < m+1 := Nat.div_lt_self (by omega) (by decide)
          have hz : 0 ∉ (maskDecode ((m+1)/2)).image Nat.succ := by simp
          have hs : finiteSetCode ((maskDecode ((m+1)/2)).image Nat.succ) =
              2 * finiteSetCode (maskDecode ((m+1)/2)) := by
            unfold finiteSetCode
            rw [Finset.sum_image]
            · simp [pow_succ, Finset.mul_sum, Nat.mul_comm]
            · intro a ha b hb h; exact Nat.succ.inj h
          have hm := Nat.mod_add_div (m+1) 2
          have hb := Nat.mod_lt (m+1) (by decide : 0<2)
          simp only [maskDecode]
          split_ifs with hbit
          · rw [finiteSetCode, Finset.sum_insert hz]
            change 1 + finiteSetCode ((maskDecode ((m+1)/2)).image Nat.succ) = m+1
            rw [hs, ih _ hd]
            omega
          · rw [hs, ih _ hd]
            omega

/-- Equality of finite binary sums follows from the canonical Mathlib binary-set encoding. -/
theorem finiteSetCode_injective : Function.Injective finiteSetCode := by
  simpa [finiteSetCode] using (Finset.geomSum_injective (n := 2) (by decide))

theorem maskDecode_finiteSetCode (F : Finset Nat) : maskDecode (finiteSetCode F) = F :=
  finiteSetCode_injective (finiteSetCode_maskDecode (finiteSetCode F))

theorem mask_subset_iff (a b : Nat) : maskDecode a ⊆ maskDecode b ↔
    ∀ i, maskMember a i = true → maskMember b i = true := by
  simp only [Finset.subset_iff, mem_maskDecode]

end EffectiveReceipts.Encoding
