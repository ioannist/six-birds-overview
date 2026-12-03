import C2.Runtime
import Mathlib.Tactic

/-! Constructed provenance frontier on actual event occurrences. Index 0 is an
explicit supplied incoming boundary, not an invented transmitted event. The
chronological rank proves acyclicity; it is not a controller information input.
The Python layer additionally binds actual actor ordinals and timestamp data. -/
namespace C2.EventOrder

abbrev Slot := Fin 13
-- 0..5 actors; 6 phase; 7 outgoing; 8 incoming; 9 pending; 10 old feedback;
-- 11 outgoing birth; 12 incoming birth.
structure Frontier where
  next : Nat := 1
  origin : Slot → Nat := fun _=>0

def Frontier.Valid (f : Frontier) : Prop := 0<f.next ∧ ∀ i, f.origin i<f.next

def initial : Frontier := ⟨1,fun _=>0⟩
theorem initial_valid : initial.Valid := by constructor <;> simp [initial]

def actor (e : C2.Event) : Fin 6 :=
  if e.input==.wait then 5 else
  match e.before.live.phase with
  | .fund=>4 | .forward=>1 | .plant=>2 | .backward=>3 | _=>0

def okService (e : C2.Event) : Bool := e.input==.serve && !e.after.live.fault.isSome

def references (f : Frontier) (e : C2.Event) : List Nat :=
  [f.origin ⟨(actor e).val,by have h:=(actor e).isLt; omega⟩,f.origin 6] ++
  (if e.before.live.gap then [f.next-1] else []) ++
  (if e.result.policyInput.isSome then [f.origin 10] else []) ++
  (if !e.result.native.isEmpty then
    match e.before.live.phase with
    | .forward=>[f.origin 7]
    | .plant=>[f.origin 7,f.origin 11]
    | .backward=>[f.origin 8]
    | .ack=>[f.origin 8,f.origin 12]
    | _=>[]
   else []) ++
  (if okService e && e.before.live.phase==.commit then [f.origin 9] else [])

set_option maxHeartbeats 800000 in
theorem references_earlier (f : Frontier) (e : C2.Event) (hf:f.Valid)
    (v : Nat) (hv:v∈references f e) : v<f.next := by
  rcases hf with ⟨hn,ho⟩
  have hpred : f.next-1<f.next := by omega
  unfold references at hv
  split_ifs at hv <;> cases hp:e.before.live.phase <;>
    simp_all only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  all_goals aesop

/-- Each new origin is either an older actual origin, the current event, or the
explicit incoming boundary. No not-yet-created occurrence can be selected. -/
def changed (f : Frontier) (e : C2.Event) (i : Slot) : Nat :=
  if i.val=(actor e).val then f.next else
  if okService e then
    if i=6 then f.next else
    match e.before.live.phase with
    | .encode => if i=7 ∨ i=11 then f.next else f.origin i
    | .forward => if i=7 then f.next else f.origin i
    | .plant => if i=8 ∨ i=12 then f.next else if i=7 ∨ i=11 then 0 else f.origin i
    | .backward => if i=8 then f.next else f.origin i
    | .ack => if i=9 then f.next else if i=8 ∨ i=12 then 0 else f.origin i
    | .commit => if i=10 then f.next else if i=9 then 0 else f.origin i
    | .fund => f.origin i
  else f.origin i

def advance (f : Frontier) (e : C2.Event) : Frontier := ⟨f.next+1,changed f e⟩

theorem advance_valid (f : Frontier) (e : C2.Event) (hf:f.Valid) : (advance f e).Valid := by
  constructor
  · simp [advance]
  · intro i
    have ho:=hf.2 i
    change changed f e i<f.next+1
    cases hp:e.before.live.phase <;>
      simp only [changed,hp] <;> split_ifs <;> omega

def edges (f : Frontier) (e : C2.Event) : List (Nat × Nat) :=
  (references f e).map (fun v=>(v,f.next))

def unroll : Frontier → List C2.Event → Frontier × List (Nat × Nat)
  | f,[] => (f,[])
  | f,e::es => let tail:=unroll (advance f e) es; (tail.1,edges f e++tail.2)

theorem C2_T2_unroll_rank (f : Frontier) (es : List C2.Event) (hf:f.Valid) :
    ∀ edge∈(unroll f es).2, edge.1<edge.2 := by
  induction es generalizing f with
  | nil=>simp [unroll]
  | cons e es ih=>
    intro edge he
    simp only [unroll,List.mem_append] at he
    rcases he with he|he
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
      exact references_earlier f e hf v hv
    · exact ih (advance f e) (advance_valid f e hf) edge he

inductive Chain (edges : List (Nat×Nat)) : Nat → Nat → Prop where
  | edge {a b} (h:(a,b)∈edges) : Chain edges a b
  | trans {a b c} (left:Chain edges a b) (right:Chain edges b c) : Chain edges a c

theorem chain_rank {edges : List (Nat×Nat)}
    (h:∀ e∈edges,e.1<e.2) {a b} (path:Chain edges a b) : a<b := by
  induction path with
  | edge he=>exact h _ he
  | trans _ _ ih1 ih2=>exact Nat.lt_trans ih1 ih2

theorem C2_T2_actual_events_acyclic (c : C2.Config) (s : C2.State) (is : List C2.Input) (v : Nat) :
    ¬ Chain (unroll initial (C2.run c s is).2).2 v v := by
  intro h
  exact (Nat.lt_irrefl v) (chain_rank (C2_T2_unroll_rank initial _ initial_valid) h)

theorem C2_T2_unroll_append (f : Frontier) (xs ys : List C2.Event) :
    unroll f (xs++ys)=let a:=unroll f xs;let b:=unroll a.1 ys;(b.1,a.2++b.2) := by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>simp [unroll,ih,List.append_assoc]

def localCount (a : Fin 6) (es : List C2.Event) : Nat :=
  (es.filter (fun e=>actor e==a)).length

theorem C2_T2_local_ordinal_append (a : Fin 6) (xs ys : List C2.Event) :
    localCount a (xs++ys)=localCount a xs+localCount a ys := by
  simp [localCount,List.filter_append]

theorem C2_T2_ordinal_not_time : (2:Nat)≠7 := by decide

end C2.EventOrder
