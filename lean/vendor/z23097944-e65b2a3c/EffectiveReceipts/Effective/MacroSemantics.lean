import EffectiveReceipts.Effective.GeneratedEquations
import Mathlib.Tactic

/-! Proofs for the derived primitive instructions. Generated equations are
literal syntax equalities; the lemmas below provide their mathematical meanings. -/
namespace EffectiveReceipts.Effective
open OracleCode GeneratedEquations

@[simp] theorem eval_ident (A : Oracle) (x : Nat) : Prim.eval A DSL.ident x=x := by
  simp [DSL.ident,Prim.eval]

@[simp] theorem eval_pred (A : Oracle) (x : Nat) : Prim.eval A Generated.pred x=x-1 := by
  rw [pred_unfold]
  simp only [Prim.eval,eval_ident,Nat.unpair_pair]
  cases x <;> simp

@[simp] theorem eval_nonzero (A : Oracle) (x : Nat) :
    Prim.eval A Generated.nonzero x=if x=0 then 0 else 1 := by
  rw [nonzero_unfold]
  simp only [Prim.eval,eval_ident,Nat.unpair_pair]
  cases x <;> simp

@[simp] theorem eval_iszero (A : Oracle) (x : Nat) :
    Prim.eval A Generated.iszero x=if x=0 then 1 else 0 := by
  rw [iszero_unfold]
  simp only [Prim.eval,eval_ident,Nat.unpair_pair]
  cases x <;> simp

@[simp] theorem eval_add (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.add (Nat.pair a b)=a+b := by
  rw [add_unfold]
  simp only [Prim.eval,Nat.unpair_pair,eval_ident]
  induction b <;> simp [*,Nat.add_assoc]

@[simp] theorem eval_sub (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.sub (Nat.pair a b)=a-b := by
  rw [sub_unfold]
  simp only [Prim.eval,Nat.unpair_pair,eval_ident,eval_pred]
  induction b <;> simp [*,Nat.sub_sub,Nat.add_comm]

@[simp] theorem eval_mul (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.mul (Nat.pair a b)=a*b := by
  rw [mul_unfold]
  simp only [Prim.eval,Nat.unpair_pair,eval_add]
  induction b <;> simp [*,Nat.mul_succ,Nat.add_comm]

/-! Generated programs frequently pass arithmetic combinators an expression
whose paired shape is not syntactically visible.  These bridges keep `Nat.pair`
opaque while exposing exactly the two decoded arguments; without them, later
proofs are forced to unfold the pairing implementation and duplicate very large
terms. -/
@[simp] theorem eval_add_unpair (A : Oracle) (x : Nat) :
    Prim.eval A Generated.add x = (Nat.unpair x).1 + (Nat.unpair x).2 := by
  calc
    Prim.eval A Generated.add x =
        Prim.eval A Generated.add (Nat.pair (Nat.unpair x).1 (Nat.unpair x).2) := by
          rw [Nat.pair_unpair]
    _ = (Nat.unpair x).1 + (Nat.unpair x).2 := eval_add A _ _

@[simp] theorem eval_sub_unpair (A : Oracle) (x : Nat) :
    Prim.eval A Generated.sub x = (Nat.unpair x).1 - (Nat.unpair x).2 := by
  calc
    Prim.eval A Generated.sub x =
        Prim.eval A Generated.sub (Nat.pair (Nat.unpair x).1 (Nat.unpair x).2) := by
          rw [Nat.pair_unpair]
    _ = (Nat.unpair x).1 - (Nat.unpair x).2 := eval_sub A _ _

@[simp] theorem eval_mul_unpair (A : Oracle) (x : Nat) :
    Prim.eval A Generated.mul x = (Nat.unpair x).1 * (Nat.unpair x).2 := by
  calc
    Prim.eval A Generated.mul x =
        Prim.eval A Generated.mul (Nat.pair (Nat.unpair x).1 (Nat.unpair x).2) := by
          rw [Nat.pair_unpair]
    _ = (Nat.unpair x).1 * (Nat.unpair x).2 := eval_mul A _ _

@[simp] theorem eval_guard (A : Oracle) (c p : Prim) (x : Nat) :
    Prim.eval A (DSL.guard c p) x=
      if Prim.eval A c x=0 then 0 else Prim.eval A p x := by
  simp only [DSL.guard,Prim.eval,eval_ident,eval_nonzero,Nat.unpair_pair]
  split_ifs <;> simp

@[simp] theorem eval_choose (A : Oracle) (c yes no : Prim) (x : Nat) :
    Prim.eval A (DSL.choose c yes no) x=
      if Prim.eval A c x=0 then Prim.eval A no x else Prim.eval A yes x := by
  simp only [DSL.choose,Prim.eval,eval_add,eval_guard,eval_iszero]
  split_ifs <;> simp_all

@[simp] theorem eval_iterate (A : Oracle) (initial step bound : Prim) (x : Nat) :
    Prim.eval A (DSL.iterate initial step bound) x=
      Nat.rec (Prim.eval A initial x)
        (fun _ state => Prim.eval A step (Nat.pair x state)) (Prim.eval A bound x) := by
  simp [DSL.iterate,Prim.eval,eval_ident]

private def halfState (n : Nat) : Nat :=
  Nat.rec (Nat.pair 0 0)
    (fun _ z => Nat.pair ((Nat.unpair z).1+(Nat.unpair z).2)
      (if (Nat.unpair z).2=0 then 1 else 0)) n

private theorem halfState_value (n : Nat) : halfState n=Nat.pair (n/2) (n%2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [halfState] at ih ⊢
      rw [ih]
      simp only [Nat.unpair_pair]
      have hm := Nat.mod_lt n (by decide : 0<2)
      have hd := Nat.mod_add_div n 2
      have hd' := Nat.mod_add_div (n+1) 2
      have hm' := Nat.mod_lt (n+1) (by decide : 0<2)
      apply congrArg₂ Nat.pair
      · omega
      · split_ifs <;> omega

@[simp] theorem eval_half (A : Oracle) (x : Nat) : Prim.eval A Generated.half x=x/2 := by
  rw [half_unfold]
  simp only [Prim.eval,eval_ident,eval_add,eval_iszero,Nat.unpair_pair]
  change (Nat.unpair (halfState x)).1=x/2
  simp [halfState_value]

@[simp] theorem eval_parity (A : Oracle) (x : Nat) : Prim.eval A Generated.parity x=x%2 := by
  rw [parity_unfold]
  simp only [Prim.eval,eval_ident,eval_add,eval_iszero,Nat.unpair_pair]
  change (Nat.unpair (halfState x)).2=x%2
  simp [halfState_value]

@[simp] theorem eval_double (A : Oracle) (x : Nat) : Prim.eval A Generated.double x=2*x := by
  rw [double_unfold]
  simp [Prim.eval,eval_ident,eval_add,two_mul]

@[simp] theorem eval_pow2 (A : Oracle) (x : Nat) : Prim.eval A Generated.pow2 x=2^x := by
  rw [pow2_unfold]
  simp only [Prim.eval,eval_ident,eval_double,Nat.unpair_pair]
  induction x with
  | zero => rfl
  | succ n ih =>
      simp only [Nat.rec_add_one, pow_succ]
      simpa [Nat.mul_comm] using ih

private theorem halve_iterate (m n : Nat) :
    Nat.rec m (fun _ v => v/2) n=m/2^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih,Nat.div_div_eq_div_mul,pow_succ]

@[simp] theorem eval_bitAt (A : Oracle) (m i : Nat) :
    Prim.eval A Generated.bitAt (Nat.pair m i)=m/2^i%2 := by
  rw [bitAt_unfold]
  simp [Prim.eval,eval_parity,eval_half,eval_ident,halve_iterate]

def setBitValue (m i : Nat) := if m/2^i%2=0 then m+2^i else m

@[simp] theorem eval_setBit (A : Oracle) (m i : Nat) :
    Prim.eval A Generated.setBit (Nat.pair m i)=setBitValue m i := by
  rw [setBit_unfold]
  rw [eval_choose]
  have hc : Prim.eval A (Prim.comp Generated.bitAt DSL.ident) (Nat.pair m i) =
      m / 2 ^ i % 2 := by
    simp only [Prim.eval, eval_ident, eval_bitAt]
  have hy : Prim.eval A Prim.left (Nat.pair m i) = m := by simp [Prim.eval]
  have hn : Prim.eval A
      (Prim.comp Generated.add
        (Prim.pair Prim.left (Prim.comp Generated.pow2 Prim.right))) (Nat.pair m i) =
      m + 2 ^ i := by
    simp only [Prim.eval, Nat.unpair_pair, eval_pow2, eval_add]
  rw [hc, hn, hy]
  rfl

theorem setBit_decode (m i : Nat) :
    Encoding.maskDecode (setBitValue m i)=insert i (Encoding.maskDecode m) := by
  apply Encoding.finiteSetCode_injective
  rw [Encoding.finiteSetCode_maskDecode]
  have hm := Nat.mod_lt (m/2^i) (by decide : 0<2)
  by_cases hi : i∈Encoding.maskDecode m
  · have hb : m/2^i%2=1 := by simpa [Encoding.maskMember] using (Encoding.mem_maskDecode m i).mp hi
    simp [setBitValue,hb,Finset.insert_eq_of_mem hi,Encoding.finiteSetCode_maskDecode]
  · have hb : m/2^i%2=0 := by
      have := (Encoding.mem_maskDecode m i).not.mp hi
      simp [Encoding.maskMember] at this
      omega
    rw [show setBitValue m i = m + 2 ^ i by simp [setBitValue, hb]]
    simp only [Encoding.finiteSetCode]
    rw [Finset.sum_insert hi]
    change m + 2 ^ i = 2 ^ i + Encoding.finiteSetCode (Encoding.maskDecode m)
    rw [Encoding.finiteSetCode_maskDecode]
    omega

@[simp] theorem eval_cons (A : Oracle) (a xs : Nat) :
    Prim.eval A Generated.cons (Nat.pair a xs)=1+Nat.pair a xs := by
  rw [cons_unfold];simp [Prim.eval,Nat.add_comm]

@[simp] theorem eval_head (A : Oracle) (xs : Nat) :
    Prim.eval A Generated.head xs=(Nat.unpair (xs-1)).1 := by
  rw [head_unfold];simp [Prim.eval,eval_pred]

@[simp] theorem eval_tail (A : Oracle) (xs : Nat) :
    Prim.eval A Generated.tail xs=(Nat.unpair (xs-1)).2 := by
  rw [tail_unfold];simp [Prim.eval,eval_pred]

/-- A recursion invariant for finite-mask containment. The third state field
records the conjunction of all inspected bit implications. -/
def maskState (a b ok : Nat) : Nat → Nat
  | 0 => Nat.pair a (Nat.pair b ok)
  | n+1 =>
      let v := maskState a b ok n
      let x := (Nat.unpair v).1
      let y := (Nat.unpair (Nat.unpair v).2).1
      let k := (Nat.unpair (Nat.unpair v).2).2
      Nat.pair (x/2) (Nat.pair (y/2)
        (if k=0 ∨ (x%2=1 ∧ y%2=0) then 0 else 1))

private theorem maskState_fields (a b n : Nat) :
    (Nat.unpair (maskState a b 1 n)).1=a/2^n ∧
    (Nat.unpair (Nat.unpair (maskState a b 1 n)).2).1=b/2^n ∧
    ((Nat.unpair (Nat.unpair (maskState a b 1 n)).2).2=1 ↔
      ∀i<n, a/2^i%2=1 → b/2^i%2=1) ∧
    (Nat.unpair (Nat.unpair (maskState a b 1 n)).2).2≤1 := by
  induction n with
  | zero => simp [maskState]
  | succ n ih =>
      obtain ⟨ha,hb,hk,h01⟩ := ih
      simp only [maskState,Nat.unpair_pair]
      rw [ha,hb]
      have hma := Nat.mod_lt (a/2^n) (by decide : 0<2)
      have hmb := Nat.mod_lt (b/2^n) (by decide : 0<2)
      constructor
      · simp [Nat.div_div_eq_div_mul,pow_succ]
      constructor
      · simp [Nat.div_div_eq_div_mul,pow_succ]
      constructor
      · constructor
        · intro hv i hi hai
          by_cases hin : i<n
          · apply hk.mp (by split_ifs at hv <;> omega) i hin hai
          · have : i=n := by omega
            subst i
            split_ifs at hv <;> omega
        · intro hall
          have hprev : ∀i<n, a/2^i%2=1 → b/2^i%2=1 := fun i hi => hall i (by omega)
          have hcurr := hall n (by omega)
          have hkeq := hk.mpr hprev
          simp only [hkeq]
          have hgood : ¬(1 = 0 ∨ (a / 2 ^ n % 2 = 1 ∧ b / 2 ^ n % 2 = 0)) := by
            rintro (hzero | ⟨ha1, hb0⟩)
            · omega
            · have hb1 := hcurr ha1
              omega
          rw [if_neg hgood]
      · split_ifs <;> omega

private def rawMaskOk (x y k : Nat) : Nat :=
  (if k = 0 then 0 else 1) *
    if (if ((if (if x % 2 = 0 then 1 else 0) = 0 then 0 else 1) +
        if y % 2 = 0 then 0 else 1) = 0 then 0 else 1) = 0 then 0 else 1

private def rawMaskState (a b : Nat) : Nat → Nat :=
  Nat.rec (Nat.pair a (Nat.pair b 1)) fun _ z =>
    Nat.pair ((Nat.unpair z).1 / 2)
      (Nat.pair ((Nat.unpair (Nat.unpair z).2).1 / 2)
        (rawMaskOk (Nat.unpair z).1 (Nat.unpair (Nat.unpair z).2).1
          (Nat.unpair (Nat.unpair z).2).2))

private theorem rawMaskOk_eq (x y k : Nat) (hk : k ≤ 1) :
    rawMaskOk x y k = if k = 0 ∨ (x % 2 = 1 ∧ y % 2 = 0) then 0 else 1 := by
  have hx := Nat.mod_lt x (by decide : 0 < 2)
  have hy := Nat.mod_lt y (by decide : 0 < 2)
  simp only [rawMaskOk]
  split_ifs <;> omega

private theorem rawMaskState_eq (a b n : Nat) : rawMaskState a b n = maskState a b 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show rawMaskState a b (n + 1) =
        Nat.pair ((Nat.unpair (rawMaskState a b n)).1 / 2)
          (Nat.pair ((Nat.unpair (Nat.unpair (rawMaskState a b n)).2).1 / 2)
            (rawMaskOk (Nat.unpair (rawMaskState a b n)).1
              (Nat.unpair (Nat.unpair (rawMaskState a b n)).2).1
              (Nat.unpair (Nat.unpair (rawMaskState a b n)).2).2)) by rfl]
      rw [ih]
      rw [show maskState a b 1 (n + 1) =
        Nat.pair ((Nat.unpair (maskState a b 1 n)).1 / 2)
          (Nat.pair ((Nat.unpair (Nat.unpair (maskState a b 1 n)).2).1 / 2)
            (if (Nat.unpair (Nat.unpair (maskState a b 1 n)).2).2 = 0 ∨
                ((Nat.unpair (maskState a b 1 n)).1 % 2 = 1 ∧
                  (Nat.unpair (Nat.unpair (maskState a b 1 n)).2).1 % 2 = 0)
              then 0 else 1)) by rfl]
      rw [rawMaskOk_eq _ _ _ (maskState_fields a b n).2.2.2]

@[simp] theorem eval_maskSubset (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.maskSubset (Nat.pair a b)=
      if Encoding.maskDecode a⊆Encoding.maskDecode b then 1 else 0 := by
  rw [maskSubset_unfold]
  simp only [Prim.eval,eval_ident,eval_half,eval_parity,eval_nonzero,eval_iszero,eval_mul,eval_add,Nat.unpair_pair]
  have hstate : (Nat.unpair (Nat.unpair (maskState a b 1 a)).2).2≤1 :=
    (maskState_fields a b a).2.2.2
  have hiff := (maskState_fields a b a).2.2.1
  have hall : (∀i<a, a/2^i%2=1 → b/2^i%2=1) ↔
      Encoding.maskDecode a⊆Encoding.maskDecode b := by
    rw [Encoding.mask_subset_iff]
    simp only [Encoding.maskMember,decide_eq_true_eq]
    constructor
    · intro h i hi
      by_cases hia : i<a
      · exact h i hia hi
      · have hp : a<2^i := by
          have hi2 : i < 2 ^ i := Nat.lt_two_pow_self
          omega
        simp [Nat.div_eq_of_lt hp] at hi
    · exact fun h i hi => h i
  change (Nat.unpair (Nat.unpair (rawMaskState a b a)).2).2 = _
  rw [rawMaskState_eq]
  rw [hall] at hiff
  split_ifs with h
  · exact hiff.mpr h
  · have : (Nat.unpair (Nat.unpair (maskState a b 1 a)).2).2≠1 := hiff.not.mpr h
    omega

private theorem tailRec_succ_left (xs i : Nat) :
    Nat.rec (motive := fun _ => Nat) xs (fun _ z => (Nat.unpair (z - 1)).2) (i + 1) =
      Nat.rec (motive := fun _ => Nat) (Nat.unpair (xs - 1)).2
        (fun _ z => (Nat.unpair (z - 1)).2) i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
      exact congrArg (fun z => (Nat.unpair (z - 1)).2) (ih xs)

@[simp] theorem eval_listNth (A : Oracle) (xs i : Nat) :
    Prim.eval A Generated.listNth (Nat.pair xs i)=
      ((Encoding.listDecode xs)[i]?).getD 0 := by
  rw [listNth_unfold]
  simp only [Prim.eval,eval_ident,eval_tail,eval_head,Nat.unpair_pair]
  induction i generalizing xs with
  | zero => cases xs <;> simp [Encoding.listDecode]
  | succ i ih =>
      rw [tailRec_succ_left]
      cases xs with
      | zero => simpa [Encoding.listDecode] using ih 0
      | succ xs =>
          simpa [Encoding.listDecode] using ih (Nat.unpair xs).2

end EffectiveReceipts.Effective
