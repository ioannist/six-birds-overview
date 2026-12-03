import TypedWhy.Routes.Operations
namespace TypedWhy
universe u v

/-- Constructor-produced endpoint data. The payload is read from the actual edge. -/
structure EndpointEvent (S : Type u) where
  source : S
  target : S
  payload : EventPayload

def RouteToken.toEvent {S : Type u} {G : RouteGraph S} (e : RouteToken G) : EndpointEvent S :=
  ⟨e.source,e.target,G.payload e.edge⟩

def Path.boundEvents {S : Type u} {G : RouteGraph S} {s t : S} :
    Path G s t → List (EndpointEvent S)
  | .nil _ => []
  | @Path.cons _ _ s m _ e p => ⟨s,m,G.payload e⟩ :: p.boundEvents

theorem bound_events_erasure {S : Type u} {G : RouteGraph S} {s t : S} (p : Path G s t) :
    p.boundEvents.map EndpointEvent.payload = p.events := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.boundEvents,Path.events,ih]

def executeLedger {S : Type u} {G : RouteGraph S} {s t : S}
    (old : List EventPayload) (p : Path G s t) : List EventPayload := old ++ p.events

structure PlanningState (A : Type u) where
  incurred : List EventPayload
  proposal : A

def replan {A : Type u} (state : PlanningState A) (proposal : A) : PlanningState A :=
  ⟨state.incurred,proposal⟩

theorem appendOnly_transitive {E : Type} {first middle last : List E}
    (a : AppendOnly first middle) (b : AppendOnly middle last) : AppendOnly first last := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨x ++ y,?_⟩
  rw [hy,hx,List.append_assoc]

theorem ledger_occurrence_persists {E : Type} {old new : List E}
    (h : AppendOnly old new) {e : E} (he : e ∈ old) : e ∈ new := by
  obtain ⟨suffix,hs⟩ := h
  rw [hs]
  exact List.mem_append_left suffix he

theorem history_map_prefix {E F : Type} (f : E → F) (old suffix : List E) :
    (old ++ suffix).map f = old.map f ++ suffix.map f := by
  simp

theorem TW_T7_append {S : Type u} {G : RouteGraph S} {s t z : S}
    (old : List EventPayload) (p : Path G s t) (q : Path G t z) :
    executeLedger old p = old ++ p.events ∧
    AppendOnly old (executeLedger old p) ∧
    executeLedger old (p.append q) = executeLedger old p ++ q.events := by
  refine ⟨rfl,⟨p.events,rfl⟩,?_⟩
  simp [executeLedger,Path.append_events,List.append_assoc]

theorem replan_preserves_incurred {A : Type u} (state : PlanningState A) (proposal : A) :
    (replan state proposal).incurred = state.incurred := rfl

/-- Same-event multiplicity cannot be removed by a prefix extension. -/
theorem duplicate_event_cannot_be_erased (e : EventPayload) : ¬ AppendOnly [e,e] [e] := by
  rintro ⟨suffix,h⟩
  have hl := congrArg List.length h
  simp at hl

end TypedWhy
