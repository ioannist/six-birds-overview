import C1.Protocol.Trace

/-! Ordered query histories of the ACTUAL native protocol events. Attempted,
consulted, successfully returned, and relative-native projections are distinct. -/
namespace C1.Receipt
open C1 Execution Protocol

def accessQueries : List Access.Record → List Query
  | [] => []
  | .blocked _ _ _ :: rs => accessQueries rs
  | .admitted q :: rs => q :: accessQueries rs

def eventQueries (e : Protocol.Event nf nb) : List Query :=
  match e.native with
  | .controller a => a.query.toList
  | .plant a => a.query.toList
  | .forward a => accessQueries a.records
  | .backward a => accessQueries a.records

def queries (es : List (Protocol.Event nf nb)) : List Query := es.flatMap eventQueries

def sourceWord (es : List (Protocol.Event nf nb)) : List Key :=
  ((queries es).filter Query.consulted).map Query.key

def relativeWord (native : List Key) (es : List (Protocol.Event nf nb)) : List Key :=
  (sourceWord es).filter (fun k => decide (k ∉ native))

theorem queries_append (a b : List (Protocol.Event nf nb)) :
    queries (a++b)=queries a++queries b := by simp [queries]

theorem C1_T5_source_append (a b : List (Protocol.Event nf nb)) :
    sourceWord (a++b)=sourceWord a++sourceWord b := by
  simp [sourceWord,queries_append]

theorem relative_append (native : List Key) (a b : List (Protocol.Event nf nb)) :
    relativeWord native (a++b)=relativeWord native a++relativeWord native b := by
  simp [relativeWord,C1_T5_source_append]

theorem support_append (a b : List (Protocol.Event nf nb)) (k : Key) :
    k∈sourceWord (a++b) ↔ k∈sourceWord a ∨ k∈sourceWord b := by
  simp [C1_T5_source_append]

def bridgeCompliant (c : Protocol.Config nf mf nb mb) (e : Protocol.Event nf nb) : Prop :=
  match e.native with
  | .forward a => ∀ r∈a.records, Access.Compliant c.forwardAllowed r
  | .backward a => ∀ r∈a.records, Access.Compliant c.backwardAllowed r
  | _ => True

/-- A consulted ticket that returned a fault is not a successful random draw. -/
def draws (es : List (Protocol.Event nf nb)) : Nat :=
  ((queries es).filter (fun q => q.consulted && q.fault.isNone)).length

def transmissions (es : List (Protocol.Event nf nb)) : Nat :=
  (es.filter (fun e => (e.phase==.forward || e.phase==.backward) && e.output.isSome)).length

theorem draws_append (a b : List (Protocol.Event nf nb)) :
    draws (a++b)=draws a+draws b := by simp [draws,queries_append]

theorem transmissions_append (a b : List (Protocol.Event nf nb)) :
    transmissions (a++b)=transmissions a+transmissions b := by simp [transmissions]

/-- Ordered source history cannot be recovered from its support set. -/
theorem support_not_multiplicity (a : Key) :
    (∀ k, k∈([a] : List Key) ↔ k∈[a,a]) ∧ ([a] : List Key)≠[a,a] := by simp

end C1.Receipt
