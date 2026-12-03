import EffectiveReceipts.Effective.MacroSemantics

namespace EffectiveReceipts.Effective
open OracleCode GeneratedEquations

def pack4 (a b c d : Nat) : Nat := Nat.pair a (Nat.pair b (Nat.pair c d))
def pack3 (a b c : Nat) : Nat := Nat.pair a (Nat.pair b c)

def frameCode : Frame → Nat
  | .pairLeft g x => Nat.pair 0 (Nat.pair g.encode x)
  | .pairRight a => Nat.pair 1 a
  | .compose f => Nat.pair 2 f.encode
  | .recursion g a n i => Nat.pair 3 (pack4 g.encode a n i)
  | .search f a i => Nat.pair 4 (pack3 f.encode a i)

def configCode (s : Config) : Nat :=
  match s.job with
  | .call p x => pack4 0 p.encode x (Encoding.listCode (s.stack.map frameCode))
  | .ret y => pack4 1 y 0 (Encoding.listCode (s.stack.map frameCode))

def haltedCode (y : Nat) := pack4 2 y 0 0
def invalidCode := pack4 3 0 0 0

def adaptOracle (A : Oracle) (scheme : Nat) : Oracle := fun n =>
  let mode := (Nat.unpair scheme).1
  let mask := (Nat.unpair scheme).2
  if mode=0 then A n else if mode=1 then A (2*n)
  else if n%2=0 then A (n/2) else Encoding.maskMember mask (n/2)

@[simp] theorem adapt_direct (A : Oracle) : adaptOracle A 0=A := by
  funext n;simp [adaptOracle,Nat.unpair_zero]

@[simp] theorem adapt_even_join (A B : Oracle) :
    adaptOracle (oracleJoin A B) (Nat.pair 1 0)=A := by
  funext n;simp [adaptOracle,oracleJoin]

@[simp] theorem adapt_finite (A : Oracle) (m : Nat) :
    adaptOracle A (Nat.pair 2 m)=oracleJoin A (finiteOracle (Encoding.maskDecode m)) := by
  funext n
  simp [adaptOracle,oracleJoin,finiteOracle,Encoding.mem_maskDecode]

/-! The generated dispatcher compares constructor tags through their canonical
pair encodings.  Keeping these closed values as lemmas prevents `simp` from
unfolding `Nat.pair` at variable arguments. -/
@[simp] private theorem pair01 : Nat.pair 0 1 = 1 := rfl
@[simp] private theorem pair10 : Nat.pair 1 0 = 2 := rfl
@[simp] private theorem pair11 : Nat.pair 1 1 = 3 := rfl
@[simp] private theorem pair02 : Nat.pair 0 2 = 4 := rfl
@[simp] private theorem pair12 : Nat.pair 1 2 = 5 := rfl
@[simp] private theorem pair20 : Nat.pair 2 0 = 6 := rfl
@[simp] private theorem pair21 : Nat.pair 2 1 = 7 := rfl
@[simp] private theorem pair22 : Nat.pair 2 2 = 8 := rfl

@[simp] private theorem unpair1 : Nat.unpair 1 = (0, 1) := by
  rw [← pair01]
  exact Nat.unpair_pair 0 1
@[simp] private theorem unpair2 : Nat.unpair 2 = (1, 0) := by
  rw [← pair10]
  exact Nat.unpair_pair 1 0
@[simp] private theorem unpair3 : Nat.unpair 3 = (1, 1) := by
  rw [← pair11]
  exact Nat.unpair_pair 1 1
@[simp] private theorem unpair4 : Nat.unpair 4 = (0, 2) := by
  rw [← pair02]
  exact Nat.unpair_pair 0 2
@[simp] private theorem unpair5 : Nat.unpair 5 = (1, 2) := by
  rw [← pair12]
  exact Nat.unpair_pair 1 2
@[simp] private theorem unpair6 : Nat.unpair 6 = (2, 0) := by
  rw [← pair20]
  exact Nat.unpair_pair 2 0
@[simp] private theorem unpair7 : Nat.unpair 7 = (2, 1) := by
  rw [← pair21]
  exact Nat.unpair_pair 2 1
@[simp] private theorem unpair8 : Nat.unpair 8 = (2, 2) := by
  rw [← pair22]
  exact Nat.unpair_pair 2 2

section NumericStepProof
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- One numeric primitive step commutes with the complete typed frame encoding. -/
theorem numeric_step_refines (A : Oracle) (scheme : Nat) (s : Config) :
    Prim.eval A Generated.numericStep (Nat.pair scheme (configCode s)) =
      match step (adaptOracle A scheme) s with
      | .halt y => haltedCode y
      | .next t _ => configCode t := by
  rcases s with ⟨job,stack⟩
  cases job with
  | call p x =>
      cases p <;>
        simp [numericStep_unfold,Prim.eval,eval_choose,eval_guard,eval_ident,
          eval_add,eval_sub,eval_mul,eval_nonzero,eval_iszero,eval_pred,
          eval_half,eval_parity,eval_double,eval_bitAt,
          configCode,frameCode,pack4,pack3,Encoding.listCode,
          Code.encode,step,adaptOracle,bit,Nat.add_comm]
      all_goals split_ifs <;> simp_all [Encoding.maskMember,Nat.add_comm] <;> omega
  | ret y =>
      cases stack with
      | nil =>
          simp [numericStep_unfold,Prim.eval,eval_choose,eval_ident,
            eval_add,eval_sub,eval_nonzero,eval_iszero,eval_pred,
            configCode,haltedCode,pack4,Encoding.listCode,step]
      | cons f fs =>
          cases f <;>
            simp [numericStep_unfold,Prim.eval,eval_choose,eval_ident,
              eval_add,eval_sub,eval_mul,eval_nonzero,eval_iszero,eval_pred,
              eval_head,eval_tail,configCode,frameCode,pack4,pack3,
              Encoding.listCode,step,Code.encode,Nat.add_comm]
          all_goals split_ifs <;>
            simp_all [frameCode, pack4, pack3, Encoding.listCode, Nat.add_comm] <;> omega

end NumericStepProof

@[simp] theorem numeric_halt_absorbs (A scheme y) :
    Prim.eval A Generated.numericStep (Nat.pair scheme (haltedCode y))=haltedCode y := by
  simp [numericStep_unfold,Prim.eval,eval_choose,eval_ident,eval_add,eval_sub,
    eval_nonzero,eval_iszero,haltedCode,pack4]

@[simp] theorem numeric_invalid_absorbs (A scheme) :
    Prim.eval A Generated.numericStep (Nat.pair scheme invalidCode)=invalidCode := by
  simp [numericStep_unfold,Prim.eval,eval_choose,eval_ident,eval_add,eval_sub,
    eval_nonzero,eval_iszero,invalidCode,pack4]

private theorem numeric_invalid_iter (A : Oracle) (scheme fuel : Nat) :
    Nat.rec invalidCode
      (fun _ c => Prim.eval A Generated.numericStep (Nat.pair scheme c)) fuel =
      invalidCode := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
      change Prim.eval A Generated.numericStep
        (Nat.pair scheme (Nat.rec invalidCode
          (fun _ c => Prim.eval A Generated.numericStep (Nat.pair scheme c)) n)) = invalidCode
      rw [ih]
      exact numeric_invalid_absorbs A scheme

/-- Shallow syntax inspection never consults an oracle. -/
def expandCode (e : Nat) : Option (List Nat) :=
  if e=0 then none else
  let (tag,payload) := Nat.unpair (e-1)
  if tag≤4 then if payload=0 then some [] else none
  else if tag≤7 then some [(Nat.unpair payload).1,(Nat.unpair payload).2]
  else if tag=8 then some [payload] else none

def ValidIndex (e : Nat) : Prop := ∃p : Code,p.encode=e

theorem expand_valid (e : Nat) : ValidIndex e ↔
    ∃children, expandCode e=some children ∧ ∀n∈children, ValidIndex n := by
  constructor
  · rintro ⟨p,rfl⟩
    cases p <;> simp [expandCode,Code.encode,ValidIndex]
    all_goals aesop
  · rintro ⟨children, hc, hv⟩
    by_cases he : e = 0
    · simp [expandCode, he] at hc
    · generalize hpair : Nat.unpair (e - 1) = tp
      rcases tp with ⟨tag, payload⟩
      have hup : Nat.pair tag payload = e - 1 := by
        have := Nat.pair_unpair (e - 1)
        simpa [hpair] using this
      have ee : e = 1 + Nat.pair tag payload := by omega
      rw [ee] at hc ⊢
      have ht : tag ≤ 8 ∨ 8 < tag := by omega
      rcases ht with ht | ht
      · have hcases : tag=0 ∨ tag=1 ∨ tag=2 ∨ tag=3 ∨ tag=4 ∨
            tag=5 ∨ tag=6 ∨ tag=7 ∨ tag=8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [expandCode] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨.zero, rfl⟩
        · simp [expandCode] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨.succ, rfl⟩
        · simp [expandCode] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨.left, rfl⟩
        · simp [expandCode] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨.right, rfl⟩
        · simp [expandCode] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨.ask, rfl⟩
        · simp [expandCode] at hc
          subst children
          obtain ⟨p, hp⟩ := hv (Nat.unpair payload).1 (by simp)
          obtain ⟨q, hq⟩ := hv (Nat.unpair payload).2 (by simp)
          exact ⟨.pair p q, by simp [Code.encode, hp, hq, Nat.pair_unpair]⟩
        · simp [expandCode] at hc
          subst children
          obtain ⟨p, hp⟩ := hv (Nat.unpair payload).1 (by simp)
          obtain ⟨q, hq⟩ := hv (Nat.unpair payload).2 (by simp)
          exact ⟨.comp p q, by simp [Code.encode, hp, hq, Nat.pair_unpair]⟩
        · simp [expandCode] at hc
          subst children
          obtain ⟨p, hp⟩ := hv (Nat.unpair payload).1 (by simp)
          obtain ⟨q, hq⟩ := hv (Nat.unpair payload).2 (by simp)
          exact ⟨.prec p q, by simp [Code.encode, hp, hq, Nat.pair_unpair]⟩
        · simp [expandCode] at hc
          subst children
          obtain ⟨p, hp⟩ := hv payload (by simp)
          exact ⟨.mu p, by simp [Code.encode, hp]⟩
      · have h4 : ¬tag ≤ 4 := by omega
        have h7 : ¬tag ≤ 7 := by omega
        have h8 : tag ≠ 8 := by omega
        simp [expandCode, h4, h7, h8] at hc

theorem expand_mass {e children} (h : expandCode e=some children) : children.sum<e := by
  by_cases he : e = 0
  · simp [expandCode, he] at h
  generalize hpair : Nat.unpair (e - 1) = tp
  rcases tp with ⟨tag, payload⟩
  have hp : (Nat.unpair payload).1 + (Nat.unpair payload).2 ≤ payload :=
    Nat.unpair_add_le payload
  have hr : payload ≤ e - 1 := by
    have hu := Nat.unpair_right_le (e - 1)
    simpa [hpair] using hu
  unfold expandCode at h
  simp only [he, ↓reduceIte, hpair] at h
  by_cases h4 : tag ≤ 4
  · simp [h4] at h
    rcases h with ⟨rfl, rfl⟩
    simp
    omega
  · by_cases h7 : tag ≤ 7
    · simp [h4, h7] at h
      cases h
      simp
      omega
    · by_cases h8 : tag = 8
      · simp [h4, h7, h8] at h
        cases h
        simp
        omega
      · simp [h4, h7, h8] at h

def validScan : Nat → List Nat → Bool
  | 0,xs => xs.isEmpty
  | _+1,[] => true
  | n+1,e::xs => match expandCode e with
      | none => false
      | some children => validScan n (children++xs)

theorem validScan_correct (xs : List Nat) (fuel : Nat) (bound : xs.sum<fuel) :
    validScan fuel xs=true ↔ ∀e∈xs,ValidIndex e := by
  induction fuel generalizing xs with
  | zero => omega
  | succ fuel ih =>
      cases xs with
      | nil => simp [validScan]
      | cons e xs =>
          cases he : expandCode e with
          | none =>
              have hn : ¬ValidIndex e := by
                intro h;obtain ⟨cs,hcs,_⟩ := (expand_valid e).mp h;rw [he] at hcs;cases hcs
              simp [validScan,he,hn]
          | some cs =>
              have hm := expand_mass he
              have hf : (cs++xs).sum<fuel := by simp at bound ⊢;omega
              rw [validScan,he,ih _ hf]
              simp only [List.mem_append,List.mem_cons,forall_eq_or_imp,forall_and]
              constructor
              · intro h
                exact ⟨(expand_valid e).mpr ⟨cs,he,fun n hn => h n (Or.inl hn)⟩,
                  fun n hn => h n (Or.inr hn)⟩
              · rintro ⟨hevalid,hx⟩ n (hn|hn)
                · obtain ⟨ys,hys,hy⟩ := (expand_valid e).mp hevalid
                  rw [he] at hys
                  cases hys
                  exact hy n hn
                · exact hx n hn

/-- The pure validator's concrete loop state. Invalid and empty states are
absorbing. This is data, not an assumed validity predicate. -/
def validatorStep : List Nat × Bool → List Nat × Bool
  | (xs,false) => (xs,false)
  | ([],true) => ([],true)
  | (e::xs,true) => match expandCode e with
      | none => (xs,false)
      | some cs => (cs++xs,true)

def validatorCode (v : List Nat × Bool) : Nat :=
  Nat.pair (Encoding.listCode v.1) (bit v.2)

def validatorOrbit (n : Nat) (v : List Nat × Bool) : List Nat × Bool :=
  Nat.rec v (fun _ st=>validatorStep st) n

def validatorVerdict (v : List Nat × Bool) : Bool := v.2 && v.1.isEmpty

section ValidatorStepProof
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem validator_step_code (A : Oracle) (input : Nat) (v : List Nat × Bool) :
    Prim.eval A Generated.validatorStep (Nat.pair input (validatorCode v))=
      validatorCode (validatorStep v) := by
  rcases v with ⟨xs,ok⟩
  cases ok with
  | false =>
      simp [validatorStep_unfold,Prim.eval,eval_choose,eval_ident,eval_add,
        eval_sub,eval_nonzero,eval_iszero,eval_mul,validatorCode,validatorStep,bit]
  | true =>
      cases xs with
      | nil =>
          simp [validatorStep_unfold,Prim.eval,eval_choose,eval_ident,eval_add,
            eval_sub,eval_nonzero,eval_iszero,eval_mul,validatorCode,validatorStep,bit,Encoding.listCode]
      | cons e xs =>
          simp only [validatorStep_unfold,Prim.eval,eval_choose,eval_ident,eval_add,
            eval_sub,eval_nonzero,eval_iszero,eval_mul,eval_head,eval_tail,eval_pred,
            validatorCode,validatorStep,bit,Encoding.listCode,Nat.unpair_pair]
          by_cases he : e=0
          · subst e
            simp [expandCode]
          · generalize hpair : Nat.unpair (e-1) = tp
            rcases tp with ⟨t,pay⟩
            have ht : t≤4 ∨ (5≤t ∧ t≤7) ∨ t=8 ∨ 8<t := by omega
            rcases ht with ht|⟨ht5,ht7⟩|ht|ht
            · have h57 : t-7=0 → ¬5-t=0 := by omega
              have h88 : t-8=0 → ¬8-t=0 := by omega
              by_cases hp : pay=0 <;>
                simp [expandCode, he, hpair, ht, hp, h57, h88,
                  Encoding.listCode, Nat.add_comm] <;>
                split_ifs <;> simp_all <;> omega
            · have h4 : ¬t≤4 := by omega
              simp [expandCode, he, hpair, h4, ht7, Encoding.listCode, Nat.add_comm] <;>
                omega
            · simp [expandCode, he, hpair, ht, Encoding.listCode, Nat.add_comm]
            ·
              have h4 : ¬t≤4 := by omega
              have h7 : ¬t≤7 := by omega
              have h8 : t≠8 := by omega
              have hp4 : pay=0 → ¬t-4=0 := by omega
              have h57 : t-7=0 → ¬5-t=0 := by omega
              have h88 : t-8=0 → ¬8-t=0 := by omega
              simp [expandCode, he, hpair, h4, h7, h8, hp4, h57, h88,
                Encoding.listCode] <;> split_ifs <;> simp_all <;> omega

end ValidatorStepProof

theorem validatorOrbit_head (n : Nat) (v : List Nat × Bool) :
    validatorOrbit (n+1) v=validatorOrbit n (validatorStep v) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [validatorOrbit] using congrArg validatorStep ih

theorem validatorOrbit_false (n : Nat) (xs : List Nat) :
    validatorOrbit n (xs,false)=(xs,false) := by
  induction n <;> simp_all [validatorOrbit,validatorStep]

theorem validatorOrbit_empty (n : Nat) : validatorOrbit n ([],true)=([],true) := by
  induction n <;> simp_all [validatorOrbit,validatorStep]

theorem validator_orbit_verdict (n : Nat) (xs : List Nat) :
    validatorVerdict (validatorOrbit n (xs,true))=validScan n xs := by
  induction n generalizing xs with
  | zero => simp [validatorOrbit,validatorVerdict,validScan]
  | succ n ih =>
      rw [validatorOrbit_head]
      cases xs with
      | nil => simp [validatorStep,validatorOrbit_empty,validatorVerdict,validScan]
      | cons e xs =>
          cases he : expandCode e with
          | none => simp [validatorStep,he,validatorOrbit_false,validatorVerdict,validScan]
          | some cs => simpa [validatorStep,he,validScan] using ih (cs++xs)

theorem validator_orbit_code (A : Oracle) (input n : Nat) (v : List Nat × Bool) :
    Nat.rec (validatorCode v)
      (fun _ st=>Prim.eval A Generated.validatorStep (Nat.pair input st)) n
      =validatorCode (validatorOrbit n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih,validator_step_code,validatorOrbit]

section ValidIndexProof
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- The numeric worklist check decides syntax only. Finite e+1 fuel is
justified by the decreasing pending-code mass, not by a halting assumption. -/
theorem valid_index_value (A : Oracle) (e : Nat) :
    Prim.eval A Generated.validIndex e = if (decode e).isSome then 1 else 0 := by
  have hscan : Prim.eval A Generated.validIndex e = if validScan (e+1) [e] then 1 else 0 := by
    rw [validIndex_unfold]
    generalize hfuel : Prim.eval A Generated.cons e = fuel
    simp only [eval_iterate,Prim.eval,eval_ident,eval_nonzero,eval_iszero,eval_mul,
      Encoding.listCode, Nat.add_zero, Nat.zero_add]
    rw [hfuel]
    have horbit := validator_orbit_code A e fuel ([e],true)
    simp only [validatorCode, Encoding.listCode, bit] at horbit
    have hinit : Nat.pair (Nat.pair e 0+1) 1 =
        Nat.pair (1+Nat.pair e 0) (if True then 1 else 0) := by
      simp [Nat.add_comm]
    rw [hinit]
    rw [horbit]
    have hfuel' : fuel=e+1 := by
      rw [← hfuel, cons_unfold]
      simp [Prim.eval]
    subst fuel
    have hh := validator_orbit_verdict (e+1) [e]
    rcases hv : validatorOrbit (e+1) ([e],true) with ⟨xs,ok⟩
    rw [hv] at hh
    cases ok <;> cases xs <;>
      simp_all [validatorCode,validatorVerdict,Encoding.listCode,bit]
  have hvalid : (decode e).isSome=true ↔ ValidIndex e := by
    constructor
    · intro h
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
      exact ⟨p,decode_sound hp⟩
    · rintro ⟨p,rfl⟩;simp [encode_decode]
  have hs : validScan (e+1) [e]=true ↔ ValidIndex e := by
    simpa using validScan_correct [e] (e+1) (by simp)
  rw [hscan]
  by_cases hv : ValidIndex e
  · simp [(hs.mpr hv),(hvalid.mpr hv)]
  · have h1 : validScan (e+1) [e]=false := by cases h : validScan (e+1) [e] <;> simp_all
    have h2 : (decode e).isSome=false := by cases h : (decode e).isSome <;> simp_all
    simp [h1,h2]

end ValidIndexProof

/-- Result-only numeric simulation; query traces continue to be owned by the
frozen typed machine and its independently proved finite-use theorem. -/
def resultCode : RunResult → Nat
  | .done y _ _ => y+1
  | .pending _ _ _ => 0

@[simp] private theorem resultCode_prepend (q : Option Query) (r : RunResult) :
    resultCode (prependResult q r) = resultCode r := by cases r <;> rfl

private theorem resultCode_eq_output (r : RunResult) :
    resultCode r = match output? r with | none => 0 | some y => y+1 := by
  cases r <;> rfl

@[simp] private theorem output_match_eq_resultCode (r : RunResult) :
    (match output? r with | none => 0 | some y => y+1) = resultCode r := by
  cases r <;> rfl

private theorem rec_head (f : Nat → Nat) (x n : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ z => f z) (n + 1) =
      Nat.rec (motive := fun _ => Nat) (f x) (fun _ z => f z) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg f (ih x)

private theorem rec_tail (f : Nat → Nat) (x n : Nat) :
    f (Nat.rec (motive := fun _ => Nat) x (fun _ z => f z) n) =
      Nat.rec (motive := fun _ => Nat) (f x) (fun _ z => f z) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem sub_test_ne (a b : Nat) :
    (a-b=0 → ¬b-a=0) ↔ a≠b := by omega

private theorem sub_sum_eq_zero (a b : Nat) :
    a-b+(b-a)=0 ↔ a=b := by omega

private theorem numeric_halted_iter (A : Oracle) (scheme fuel y : Nat) :
    Nat.rec (haltedCode y)
      (fun _ c => Prim.eval A Generated.numericStep (Nat.pair scheme c)) fuel =
      haltedCode y := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
      change Prim.eval A Generated.numericStep
        (Nat.pair scheme (Nat.rec (haltedCode y)
          (fun _ c => Prim.eval A Generated.numericStep (Nat.pair scheme c)) n)) = haltedCode y
      rw [ih]
      exact numeric_halt_absorbs A scheme y

theorem numeric_iteration_output (A : Oracle) (scheme fuel : Nat) (s : Config) :
    (let final := Nat.rec (configCode s)
      (fun _ c => Prim.eval A Generated.numericStep (Nat.pair scheme c)) fuel
     if (Nat.unpair final).1=2 then (Nat.unpair (Nat.unpair final).2).1+1 else 0)
      = resultCode (runTrace (adaptOracle A scheme) fuel s) := by
  induction fuel generalizing s with
  | zero => cases s with | mk j ks => cases j <;> simp [configCode,pack4,runTrace,resultCode]
  | succ n ih =>
      dsimp only
      rw [rec_tail (fun c => Prim.eval A Generated.numericStep (Nat.pair scheme c))
        (configCode s) n, numeric_step_refines]
      cases hs : step (adaptOracle A scheme) s with
      | halt y =>
          rw [numeric_halted_iter]
          simp [haltedCode,pack4,runTrace,hs,resultCode]
      | next t q =>
          rw [runTrace, hs]
          change _ = resultCode (prependResult q (runTrace (adaptOracle A scheme) n t))
          simpa only [resultCode_prepend] using ih t

section BoundedObserverProof
set_option maxRecDepth 10000

theorem bounded_observer_correct (A : Oracle) (scheme e x fuel : Nat) :
    Prim.eval A Generated.boundedObserver (pack4 scheme e x fuel)=
      match evalBounded (adaptOracle A scheme) e x fuel with
      | none => 0 | some y => y+1 := by
  rw [boundedObserver_unfold]
  simp only [eval_iterate,Prim.eval,eval_choose,eval_ident,eval_add,eval_sub,
    eval_nonzero,eval_iszero,valid_index_value,pack4,Nat.unpair_pair]
  cases hd : decode e with
  | none =>
      have hh : evalBounded (adaptOracle A scheme) e x fuel=none := by
        by_contra hn
        obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hn
        have hdom : x∈domain (adaptOracle A scheme) e := ⟨fuel,y,hy⟩
        have := (domain_iff_sem_dom _ _ _).mp hdom
        simpa [codeOfIndex,hd,sem_nowhere] using this
      have stable := numeric_invalid_iter A scheme fuel
      have stable' : Nat.rec (Nat.pair 3 (Nat.pair 0 (Nat.pair 0 0)))
          (fun _ state => Prim.eval A Generated.numericStep (Nat.pair scheme state)) fuel =
          Nat.pair 3 (Nat.pair 0 (Nat.pair 0 0)) := by
        simpa [invalidCode,pack4] using stable
      simp [hd,hh,stable',invalidCode,pack4,sub_test_ne,sub_sum_eq_zero]
  | some p =>
      have he : p.encode=e := decode_sound hd
      simpa [hd,he,codeOfIndex,configCode,pack4,evalBounded,run_eq_runTrace,
        sub_test_ne,sub_sum_eq_zero,Encoding.listCode]
        using numeric_iteration_output A scheme fuel ⟨.call p x,[]⟩

end BoundedObserverProof

@[simp] theorem bounded_observer_pair (A : Oracle) (scheme e x fuel : Nat) :
    Prim.eval A Generated.boundedObserver (Nat.pair scheme (Nat.pair e (Nat.pair x fuel)))=
      match evalBounded (adaptOracle A scheme) e x fuel with
      | none=>0 | some y=>y+1 := bounded_observer_correct A scheme e x fuel

end EffectiveReceipts.Effective
