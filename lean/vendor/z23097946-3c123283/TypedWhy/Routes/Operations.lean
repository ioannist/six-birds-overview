import TypedWhy.Paths
import TypedWhy.FiniteSearch
namespace TypedWhy
universe u v

def Path.append {S : Type u} {G : RouteGraph S} {s t z : S} :
    Path G s t → Path G t z → Path G s z
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

def Path.length {S : Type u} {G : RouteGraph S} {s t : S} : Path G s t → Nat
  | .nil _ => 0
  | .cons _ p => p.length + 1

theorem Path.append_assoc {S : Type u} {G : RouteGraph S} {s t z w : S}
    (p : Path G s t) (q : Path G t z) (r : Path G z w) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.append, ih]

theorem Path.append_events {S : Type u} {G : RouteGraph S} {s t z : S}
    (p : Path G s t) (q : Path G t z) :
    (p.append q).events = p.events ++ q.events := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.append, Path.events, ih]

theorem Path.append_acquired {S : Type u} {G : RouteGraph S} {s t z : S}
    (p : Path G s t) (q : Path G t z) :
    (p.append q).acquired = (p.acquired || q.acquired) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.append, Path.acquired, ih, Bool.or_assoc]

theorem Path.append_length {S : Type u} {G : RouteGraph S} {s t z : S}
    (p : Path G s t) (q : Path G t z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [Path.append,Path.length]
  | cons e p ih => simp [Path.append, Path.length, ih]; omega

def EdgeAllowed {S : Type u} (G : RouteGraph S) :=
  {s t : S} → G.Edge s t → Bool

def Path.Permitted {S : Type u} {G : RouteGraph S} (ok : EdgeAllowed G)
    {s t : S} : Path G s t → Prop
  | .nil _ => True
  | .cons e p => ok e = true ∧ p.Permitted ok

theorem Path.permitted_append {S : Type u} {G : RouteGraph S} (ok : EdgeAllowed G)
    {s t z : S} (p : Path G s t) (q : Path G t z)
    : p.Permitted ok → q.Permitted ok → (p.append q).Permitted ok := by
  induction p with
  | nil => intro _ hq; exact hq
  | cons e p ih => intro hp hq; exact ⟨hp.1, ih q hp.2 hq⟩

def allEdges {S : Type u} (G : RouteGraph S) : EdgeAllowed G := fun _ => true

def unpaidEdges {S : Type u} (G : RouteGraph S) : EdgeAllowed G :=
  fun e => !(G.payload e).acquisition

theorem Path.all_permitted {S : Type u} {G : RouteGraph S} {s t : S} (p : Path G s t) :
    p.Permitted (allEdges G) := by
  induction p with
  | nil => trivial
  | cons e p ih => exact ⟨rfl, ih⟩

theorem Path.unpaid_iff {S : Type u} {G : RouteGraph S} {s t : S} (p : Path G s t) :
    p.Permitted (unpaidEdges G) ↔ p.acquired = false := by
  induction p with
  | nil => simp [Path.Permitted, Path.acquired]
  | cons e p ih =>
    simp only [Path.Permitted, Path.acquired, unpaidEdges, ih]
    cases (G.payload e).acquisition <;> cases p.acquired <;> decide

/-- A restriction is an actual dependent edge subtype, not a relabelled graph. -/
def restrictGraph {S : Type u} (G : RouteGraph S) (ok : EdgeAllowed G) : RouteGraph S where
  Edge := fun s t => {e : G.Edge s t // ok e = true}
  payload := fun e => G.payload e.val

def Path.forgetRestriction {S : Type u} {G : RouteGraph S} {ok : EdgeAllowed G}
    {s t : S} : Path (restrictGraph G ok) s t → Path G s t
  | .nil _ => .nil _
  | .cons e p => .cons e.val p.forgetRestriction

theorem Path.forgotten_permitted {S : Type u} {G : RouteGraph S} {ok : EdgeAllowed G}
    {s t : S} (p : Path (restrictGraph G ok) s t) :
    p.forgetRestriction.Permitted ok := by
  induction p with
  | nil => trivial
  | cons e p ih => exact ⟨e.property, ih⟩

def Path.toRestriction {S : Type u} {G : RouteGraph S} {ok : EdgeAllowed G}
    {s t : S} : (p : Path G s t) → p.Permitted ok → Path (restrictGraph G ok) s t
  | .nil s, _ => .nil s
  | .cons e p, h => .cons ⟨e,h.1⟩ (p.toRestriction h.2)

theorem Path.restriction_roundtrip {S : Type u} {G : RouteGraph S} {ok : EdgeAllowed G}
    {s t : S} (p : Path G s t) (h : p.Permitted ok) :
    (p.toRestriction h).forgetRestriction = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.toRestriction, Path.forgetRestriction, ih]

/-- Bundling retains the actual edge; parallel same-price edges remain distinct. -/
structure RouteToken {S : Type u} (G : RouteGraph S) where
  source : S
  target : S
  edge : G.Edge source target

structure FiniteRouteGraph {S : Type u} (G : RouteGraph S) where
  states : FiniteCarrier S
  tokens : List (RouteToken G)
  complete : ∀ s t (e : G.Edge s t), RouteToken.mk s t e ∈ tokens

end TypedWhy
