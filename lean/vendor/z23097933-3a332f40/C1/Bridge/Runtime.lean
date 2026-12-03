import C1.Bridge.Span
import C1.Access.Program
import C1.LawExecution

namespace C1.Mediation
open C1 Execution Access Weighted B2.Stored
open scoped BigOperators

structure RawTable (n o m i : Nat) where
  left : V (Fin o) m
  right : V (Fin i) m
  rows : V (Weighted.Row (Pick (Fin n) (Fin m))) (n*o)

def RawTable.span (T : RawTable n o m i) : Span (Fin o) (Fin m) (Fin i) :=
  ⟨T.left.get,T.right.get⟩

def RawTable.row (T : RawTable n o m i) (z : Fin n) (a : Fin o) :=
  T.rows.get (C1.address z a)

def RawTable.Valid (T : RawTable n o m i) : Prop :=
  ∀ z a z' p, 0<weight (z',Sum.inr p) (T.row z a).cells → T.left.get p=a

instance (T : RawTable n o m i) : Decidable T.Valid := by
  unfold RawTable.Valid
  infer_instance

def check (T : RawTable n o m i) : Bool := decide T.Valid

 theorem C1_T2_checked_iff (T : RawTable n o m i) : check T=true ↔ T.Valid := by
  simp [check]

structure Stored (n o m i : Nat) where
  table : RawTable n o m i
  valid : table.Valid
  initial : Access.Program (Fin n)
  key : Key

def admitTable (T : RawTable n o m i) (init : Access.Program (Fin n)) (key : Key) :
    Option (Stored n o m i) :=
  if h:T.Valid then some ⟨T,h,init,key⟩ else none

 theorem C1_T2_admitted (T : RawTable n o m i) (init : Access.Program (Fin n)) (key : Key) :
    (∃ B,admitTable T init key=some B) ↔ T.Valid := by
  by_cases h:T.Valid <;> simp [admitTable,h]

def Stored.selected (B : Stored n o m i) : Selected (Fin n) (Fin o) (Fin m) (Fin i) :=
  ⟨B.table.span,B.table.row,B.valid⟩

structure RunResult (n i : Nat) where
  value : Delivered (Fin n) (Fin i)
  used : List Key
  records : List Access.Record
  work : Nat

/-- Metered decoding reads only the selected right-map cell. -/
def decodeProbe (T : RawTable n o m i) : Pick (Fin n) (Fin m) → Delivered (Fin n) (Fin i) × Nat
  | (z,.inl f) => ((z,.inl f),0)
  | (z,.inr p) => let r:=T.right.probe p; ((z,.inr r.1),r.2)

 theorem decodeProbe_value (T : RawTable n o m i) (a : Pick (Fin n) (Fin m)) :
    (decodeProbe T a).1=decode T.span a := by
  rcases a with ⟨z,f|p⟩ <;> simp [decodeProbe,decode,RawTable.span]

/-- Actual linked row lookup, gated ticket call, compressed selection, and linked
right-map decoding. No source or receiver private state is an extra argument. -/
def invoke (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick : Nat) (used : List Key) (p : Provider) : RunResult n i :=
  let load:=B.table.rows.probe (C1.address z a)
  let row:=load.1
  let rd:Option ReadResult:=if total row.cells=1 then none else
    some (Access.read ctx allow B.key tick used (total row.cells) p)
  let ans:Except BridgeFault Nat:=match rd with | none=>.ok 0 | some r=>r.value
  let baseUsed:=match rd with | none=>used | some r=>r.used
  let logs:=match rd with | none=>[] | some r=>[r.record]
  let work:=2+load.2+(match rd with | none=>0 | some r=>r.work)
  match ans with
  | .error f=>⟨(z,.inl f),baseUsed,logs,work⟩
  | .ok t=>
    let s:=C1.selectProbe row.cells t
    match s.1 with
    | none=>⟨(z,.inl (.node .invalidTicket)),baseUsed,logs,work+s.2⟩
    | some b=>let dec:=decodeProbe B.table b
              ⟨dec.1,baseUsed,logs,work+s.2+dec.2⟩

 theorem C1_T3_mediator_access (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick : Nat) (used : List Key) (p : Provider) :
    ∀ r∈(invoke B ctx allow z a tick used p).records, Access.Compliant allow r := by
  have h:=Access.C1_T3_read_compliant ctx allow B.key tick used (total (B.table.row z a).cells) p
  unfold RawTable.row at h
  unfold invoke
  simp only [V.probe_value]
  by_cases hd : total (B.table.rows.get (C1.address z a)).cells = 1
  · generalize hs : (selectProbe (B.table.rows.get (C1.address z a)).cells 0).1 = opt
    cases opt <;> simp [hd, hs]
  ·
    generalize hr : Access.read ctx allow B.key tick used
      (total (B.table.rows.get (C1.address z a)).cells) p = r
    rw [hr] at h
    cases hv : r.value with
    | error f =>
      simp [hd, hr, hv]
      exact h
    | ok t =>
      generalize hs : (selectProbe (B.table.rows.get (C1.address z a)).cells t).1 = opt
      cases opt <;> simp_all [hd, hr, hv, hs]

 theorem C1_T3_mediator_replay (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick horizon : Nat) (used : List Key) (p q : Provider)
    (h:Access.ReleasedEq ctx allow horizon p q) (ht:tick≤horizon) :
    invoke B ctx allow z a tick used p=invoke B ctx allow z a tick used q := by
  have hr:=Access.C1_T3_read_replay ctx allow horizon p q h tick ht used B.key
    (total (B.table.row z a).cells)
  simp only [invoke,RawTable.row,V.probe_value] at *
  rw [hr]

 theorem C1_T2_invocation_ticket (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick : Nat) (used : List Key)
    (hk:B.key∈allow) (ready:TicketReady ctx B.key tick used)
    (t : Fin (total (B.table.row z a).cells)) :
    (invoke B ctx allow z a tick used (fun _ _=>some t.val)).value =
      ((select (B.table.row z a).cells t.val).map (decode B.table.span)).getD
        (z,.inl (.node .invalidTicket)) := by
  have hs:∃ b,select (B.table.row z a).cells t.val=some b :=
    (B.table.row z a).no_out_of_range_leaf t
  rcases hs with ⟨b,hb⟩
  by_cases hd:total (B.table.row z a).cells=1
  · have ht:t.val=0 := by have hh:=t.isLt; omega
    have hb0 : select (B.table.row z a).cells 0=some b := by simpa [ht] using hb
    simp only [RawTable.row] at hd hb0 ⊢
    simp [invoke,hd,ht,C1.selectProbe_value,hb0,decodeProbe_value]
  · have hg:=Execution.gate_success ctx B.key tick used (total (B.table.row z a).cells)
      (fun _ _=>some t.val) ready.source ready.visits t.val ready.found ready.permitted
      ready.installed ready.released ready.fresh rfl t.isLt
    simp only [RawTable.row] at hd hb hg ⊢
    simp [invoke,hd,Access.read,hk,hg.1,hg.2.1,C1.selectProbe_value,hb,decodeProbe_value]

 theorem invoke_unit_value (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick : Nat) (used : List Key) (p : Provider)
    (h : total (B.table.row z a).cells=1) :
    (invoke B ctx allow z a tick used p).value =
      ((select (B.table.row z a).cells 0).map (decode B.table.span)).getD
        (z,.inl (.node .invalidTicket)) := by
  have hs : ∃ b, select (B.table.row z a).cells 0=some b := by
    simpa using (B.table.row z a).no_out_of_range_leaf ⟨0, by omega⟩
  rcases hs with ⟨b,hb⟩
  simp only [RawTable.row] at h hb ⊢
  simp [invoke,h,C1.selectProbe_value,hb,decodeProbe_value]

 theorem C1_T2_actual_mediator_law (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (z : Fin n) (a : Fin o) (tick : Nat) (used : List Key) (hk:B.key∈allow)
    (ready:TicketReady ctx B.key tick used) (y : Delivered (Fin n) (Fin i)) :
    ((∑ t : Fin (total (B.table.row z a).cells),
      if (invoke B ctx allow z a tick used (fun _ _=>some t.val)).value=y then 1 else 0 : Nat) : Rat)
      /total (B.table.row z a).cells = B.selected.kernel (z,a) y := by
  have hh:=B.selected.C1_T2_delivery_histogram z a y
  have eqs : ∀ t:Fin (total (B.table.row z a).cells),
    ((invoke B ctx allow z a tick used (fun _ _=>some t.val)).value=y) ↔
    (select (B.table.row z a).cells t.val).map (decode B.table.span)=some y := by
    intro t
    rw [C1_T2_invocation_ticket B ctx allow z a tick used hk ready t]
    apply Execution.option_default_eq_iff
    rcases (B.table.row z a).no_out_of_range_leaf t with ⟨v,hv⟩
    exact ⟨decode B.table.span v,by simp [hv]⟩
  simp_rw [eqs]
  exact hh
end C1.Mediation
