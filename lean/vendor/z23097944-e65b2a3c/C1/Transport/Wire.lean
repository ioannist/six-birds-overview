import C1.Transport.Sources
import C1.Protocol.Sampling

/-! Actual finite row re-indexing implements a nonidentity wire encoding. It
changes neither the plant command nor the right interpretation, but it may
change linked-row lookup cost. No equal-cost premise is inferred from meaning. -/
namespace C1.Wire
open C1 Weighted Mediation Execution B2.Stored
open scoped BigOperators

def flip (x : Fin 2) : Fin 2 := ⟨1-x.val,by have h:=x.isLt; omega⟩
@[simp] theorem flip_flip (x : Fin 2) : flip (flip x)=x := by
  apply Fin.ext
  have h:=x.isLt
  simp only [flip]
  omega

def table (T : RawTable n 2 m i) : RawTable n 2 m i where
  left:=V.tabulate m (fun k=>flip (T.left.get k))
  right:=T.right
  rows:=V.tabulate (n*2) (fun j=>
    T.row ⟨j.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr j.isLt⟩
      (flip ⟨j.val%2,Nat.mod_lt _ (by decide)⟩))

theorem table_row (T : RawTable n 2 m i) (z : Fin n) (a : Fin 2) :
    (table T).row z a=T.row z (flip a) := by
  fin_cases a <;> simp only [RawTable.row,table,V.get_tabulate,address]
  all_goals congr 1
  all_goals apply Fin.ext
  all_goals simp [flip,Nat.add_div,Nat.mul_div_right]

theorem table_valid (T : RawTable n 2 m i) (h:T.Valid) : (table T).Valid := by
  intro z a z' p hp
  rw [table_row] at hp
  have hl:=h z (flip a) z' p hp
  simp only [table,V.get_tabulate]
  rw [hl,flip_flip]

def stored (B : Stored n 2 m i) : Stored n 2 m i :=
  ⟨table B.table,table_valid B.table B.valid,B.initial,B.key⟩

theorem recoded_row (B : Stored n 2 m i) (z : Fin n) (a : Fin 2) :
    (stored B).table.row z (flip a)=B.table.row z a := by
  simp [stored,table_row]

theorem decode_unchanged (T : RawTable n 2 m i) (p : Pick (Fin n) (Fin m)) :
    decode (table T).span p=decode T.span p := by
  rcases p with ⟨z,f|k⟩ <;> rfl

  theorem C1_T5_wire_delivered_row (B : Stored n 2 m i) (z : Fin n) (a : Fin 2) :
    (stored B).selected.deliveredRow z (flip a)=B.selected.deliveredRow z a := by
  simp only [Stored.selected,Selected.deliveredRow]
  change mapRow (decode (table B.table).span) ((table B.table).row z (flip a)) =
    mapRow (decode B.table.span) (B.table.row z a)
  rw [table_row,flip_flip]
  congr 1

theorem C1_T5_wire_law (B : Stored n 2 m i) (z : Fin n) (a : Fin 2)
    (y : Delivered (Fin n) (Fin i)) :
    (stored B).selected.kernel (z,flip a) y=B.selected.kernel (z,a) y := by
  change ((stored B).selected.deliveredRow z (flip a)).law y=(B.selected.deliveredRow z a).law y
  rw [C1_T5_wire_delivered_row]

/-- Actual compressed selection and right-map decoding, including refusals. -/
  theorem C1_T5_wire_ticket (B : Stored n 2 m i) (z : Fin n) (a : Fin 2) (t:Nat) :
    ((select ((stored B).table.row z (flip a)).cells t).map (decode (stored B).table.span))=
      (select (B.table.row z a).cells t).map (decode B.table.span) := by
  rw [recoded_row]
  congr 1

/-- Lookup address changes by at most one. Decoder traversal and interval work
are unchanged; these are the only new row-lookup units in the native mediator. -/
theorem C1_T5_wire_lookup_bound (T : RawTable n 2 m i) (z : Fin n) (a : Fin 2) :
    ((table T).rows.probe (address z (flip a))).2≤(T.rows.probe (address z a)).2+1 ∧
    (T.rows.probe (address z a)).2≤((table T).rows.probe (address z (flip a))).2+1 := by
  simp only [V.probe_cost,address,flip]
  have h:=a.isLt
  omega

/-- Explicit actual ticket invocation theorem; no public specification callback
is substituted for the interpreter. The key/context gates remain the same. -/
theorem C1_T5_wire_invoke (B : Stored n 2 m i) (ctx:Context) (allow:List Key)
    (z:Fin n) (a:Fin 2) (tick:Nat) (used:List Key) (hk:B.key∈allow)
    (ready:TicketReady ctx B.key tick used) (t:Fin (total (B.table.row z a).cells)) :
    (invoke (stored B) ctx allow z (flip a) tick used (fun _ _=>some t.val)).value=
      (invoke B ctx allow z a tick used (fun _ _=>some t.val)).value := by
  have ht:total ((stored B).table.row z (flip a)).cells=total (B.table.row z a).cells := by
    rw [recoded_row]
  rw [C1_T2_invocation_ticket B ctx allow z a tick used hk ready t]
  have h:=C1_T2_invocation_ticket (stored B) ctx allow z (flip a) tick used hk ready
    (⟨t.val,by simpa [ht] using t.isLt⟩ : Fin (total ((stored B).table.row z (flip a)).cells))
  simpa [C1_T5_wire_ticket] using h

def controllerOutput : Value 8 4 → Value 8 4
  | .inl f=>.inl f
  | .inr (s,o)=>.inr (s,if h:o.val<2 then ⟨1-o.val,by omega⟩ else o)

def controllerTable : Table 8 4 4 := Table.tabulate
  (fun s u=>mapRow controllerOutput (Laboratory.controllerCode.row s u))

theorem C1_T5_controller_encoded (s:Fin 8) (u:Fin 4) (t:Nat) :
    (controllerTable.eval s u t).1=
      (Laboratory.controllerCode.eval s u t).1.map controllerOutput := by
  simp [C1_T1_table_value,controllerTable,row_tabulate,mapRow,select_map]

/-- A finite sequence of compatible represented primitive equations lifts to
all words. The concrete controller/mediator equations above discharge the new
wire-local obligations; the unchanged plant/return/ack equations are identities. -/
def evolve (step:S→I→S) : S→List I→S
  | s,[]=>s | s,i::is=>evolve step (step s i) is

theorem C1_T5_lift_word (a:S→I→S) (b:T→J→T) (encode:S→T) (input:I→J)
    («local»:∀ s i,b (encode s) (input i)=encode (a s i)) (s:S) (w:List I) :
    evolve b (encode s) (w.map input)=encode (evolve a s w) := by
  induction w generalizing s with
  | nil=>rfl
  | cons i is ih=>simp [evolve,«local»,ih]

/-- Nonidentity encoding at the public wire, compensated by the actual stored
mediator. It is not a change of the intended receiver command. -/
theorem clean_example (b:Bool) :
    (stored BridgeExamples.clean).selected.kernel
      (0,flip (BridgeExamples.bit (!b))) (0,.inr (BridgeExamples.bit b))=1 := by
  rw [C1_T5_wire_law]
  exact BridgeExamples.C1_T2_clean_law b

end C1.Wire
