import TypedWhy.History
namespace TypedWhy
universe u v

structure RouteGraph (S : Type u) where
  Edge : S → S → Type v
  payload : {s t : S} → Edge s t → EventPayload

inductive Path {S : Type u} (G : RouteGraph.{u, v} S) : S → S → Type (max u v) where
  | nil (s : S) : Path G s s
  | cons {s m t : S} (edge : G.Edge s m) (tail : Path G m t) : Path G s t

def Path.acquired {S : Type u} {G : RouteGraph S} {s t : S} : Path G s t → Bool
  | .nil _ => false
  | .cons edge tail => (G.payload edge).acquisition || tail.acquired

def Path.events {S : Type u} {G : RouteGraph S} {s t : S} : Path G s t → List EventPayload
  | .nil _ => []
  | .cons edge tail => G.payload edge :: tail.events

def ReachableGoal {S : Type u} (G : RouteGraph S) (s : S) (goal : S → Prop) : Prop :=
  ∃ t, goal t ∧ Nonempty (Path G s t)

def FreeReachableGoal {S : Type u} (G : RouteGraph S) (s : S) (goal : S → Prop) : Prop :=
  ∃ t, goal t ∧ ∃ p : Path G s t, p.acquired = false

def NecessaryAcquisition {S : Type u} (G : RouteGraph S) (s : S) (goal : S → Prop) : Prop :=
  ReachableGoal G s goal ∧ ∀ t, ∀ p : Path G s t, goal t → p.acquired = true

theorem identity_has_no_acquisition {S : Type u} (G : RouteGraph S) (s : S) :
    (Path.nil (G := G) s).acquired = false := rfl

theorem identity_has_no_events {S : Type u} (G : RouteGraph S) (s : S) :
    (Path.nil (G := G) s).events = [] := rfl

end TypedWhy
