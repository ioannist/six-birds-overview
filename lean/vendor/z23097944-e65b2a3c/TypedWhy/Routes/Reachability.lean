import TypedWhy.Routes.Operations
namespace TypedWhy
universe u v

/-- Independently checkable lower paths and an edge-closed upper set. -/
structure ReachCertificate {S : Type u} (G : RouteGraph S) (ok : EdgeAllowed G) (start : S) where
  contains : S → Bool
  root : contains start = true
  witness : ∀ t, contains t = true → {p : Path G start t // p.Permitted ok}
  closed : ∀ {s t}, (e : G.Edge s t) → contains s = true → ok e = true → contains t = true

theorem Path.in_edgeClosed {S : Type u} {G : RouteGraph S} (ok : EdgeAllowed G)
    (K : S → Prop) (hc : ∀ {s t}, (e : G.Edge s t) → K s → ok e = true → K t)
    {s t : S} (p : Path G s t) : K s → p.Permitted ok → K t := by
  induction p with
  | nil => intro hs _; exact hs
  | cons e p ih => intro hs hp; exact ih (hc e hs hp.1) hp.2

theorem ReachCertificate.exact {S : Type u} {G : RouteGraph S} {ok : EdgeAllowed G}
    {s : S} (C : ReachCertificate G ok s) (t : S) :
    C.contains t = true ↔ ∃ p : Path G s t, p.Permitted ok := by
  constructor
  · intro h; exact ⟨(C.witness t h).val, (C.witness t h).property⟩
  · rintro ⟨p,hp⟩
    exact p.in_edgeClosed ok (fun x => C.contains x = true) C.closed C.root hp

def routeMissing {S : Type u} (F : FiniteCarrier S) (K : S → Bool) : Nat :=
  countTrue F.elements (fun s => !(K s))

def routeInsert {S : Type u} [DecidableEq S] (K : S → Bool) (t : S) : S → Bool :=
  fun s => if s = t then true else K s

theorem route_insert_extends {S : Type u} [DecidableEq S] (K : S → Bool) (s t : S)
    (h : K s = true) : routeInsert K t s = true := by simp [routeInsert, h]

theorem route_missing_insert {S : Type u} [DecidableEq S] (F : FiniteCarrier S)
    (K : S → Bool) (t : S) (ht : K t = false) :
    routeMissing F (routeInsert K t) < routeMissing F K := by
  apply countTrue_strict
  · intro s _ h; by_cases e : s = t
    · simp [routeInsert,e] at h
    · simpa [routeInsert,e] using h
  · exact ⟨t, F.mem_elements t, by simp [routeInsert], by simp [ht]⟩

theorem route_missing_zero {S : Type u} (F : FiniteCarrier S) (K : S → Bool)
    (h : routeMissing F K ≤ 0) : ∀ s, K s = true := by
  intro s
  cases hs : K s with
  | true => rfl
  | false =>
    have : 0 < routeMissing F K := countTrue_positive F.elements (fun t => !(K t))
      (F.mem_elements s) (by simp [hs])
    omega

/-- Constructively add one reached endpoint per recursive call.
The counter bounds missing states, not admissible path lengths. -/
def saturateReach {S : Type u} (G : RouteGraph S) (F : FiniteRouteGraph G)
    (ok : EdgeAllowed G) (start : S) [DecidableEq S] :
    (fuel : Nat) → (K : S → Bool) → K start = true →
    (∀ t, K t = true → {p : Path G start t // p.Permitted ok}) →
    routeMissing F.states K ≤ fuel → ReachCertificate G ok start
  | 0, K, hroot, paths, hbound =>
    ⟨K,hroot,paths,fun _ _ _ => route_missing_zero F.states K hbound _⟩
  | fuel+1, K, hroot, paths, hbound => by
    match searchList (fun e : RouteToken G =>
        K e.source = true ∧ ok e.edge = true ∧ K e.target = false) F.tokens with
    | .absent no =>
      refine ⟨K,hroot,paths,?_⟩
      intro s t e hs he
      cases ht : K t with
      | true => rfl
      | false => exact False.elim (no ⟨s,t,e⟩ (F.complete s t e) ⟨hs,he,ht⟩)
    | .found e _ h =>
      let p := paths e.source h.1
      let step : Path G e.source e.target := .cons e.edge (.nil _)
      let joined : {p : Path G start e.target // p.Permitted ok} :=
        ⟨p.val.append step, p.val.permitted_append ok step p.property ⟨h.2.1,True.intro⟩⟩
      have newPaths : ∀ t, routeInsert K e.target t = true →
          {p : Path G start t // p.Permitted ok} := by
        intro t ht
        by_cases eq : t = e.target
        · subst t; exact joined
        · exact paths t (by simpa [routeInsert,eq] using ht)
      have drop := route_missing_insert F.states K e.target h.2.2
      exact saturateReach G F ok start fuel (routeInsert K e.target)
        (route_insert_extends K start e.target hroot) newPaths (by omega)

def reachClose {S : Type u} (G : RouteGraph S) (F : FiniteRouteGraph G)
    (ok : EdgeAllowed G) (start : S) : ReachCertificate G ok start := by
  letI : DecidableEq S := F.states.decEq
  let K : S → Bool := fun s => decide (s = start)
  apply saturateReach G F ok start (routeMissing F.states K) K
  · simp [K]
  · intro t ht
    have he : t = start := of_decide_eq_true ht
    subst t; exact ⟨.nil start,True.intro⟩
  · exact Nat.le_refl _

inductive GoalReachResult {S : Type u} (G : RouteGraph.{u, v} S) (ok : EdgeAllowed G)
    (s : S) (goal : S → Bool) : Type (max u v) where
  | found (t : S) (isGoal : goal t = true) (path : Path G s t) (allowed : path.Permitted ok)
  | excluded (certificate : ReachCertificate G ok s)
      (noGoal : ∀ t, certificate.contains t = true → goal t = false)

def reachableGoalCheck {S : Type u} (G : RouteGraph S) (F : FiniteRouteGraph G)
    (ok : EdgeAllowed G) (s : S) (goal : S → Bool) : GoalReachResult G ok s goal := by
  let C := reachClose G F ok s
  match searchFinite F.states (fun t => C.contains t = true ∧ goal t = true) with
  | .found t h => exact .found t h.2 (C.witness t h.1).val (C.witness t h.1).property
  | .absent no =>
    exact .excluded C (by
      intro t ht
      cases hg : goal t with
      | false => rfl
      | true => exact False.elim (no t ⟨ht,hg⟩))

theorem TW_T3_routes {S : Type u} (G : RouteGraph S) (F : FiniteRouteGraph G)
    (s t : S) : (reachClose G F (allEdges G) s).contains t = true ↔ Nonempty (Path G s t) := by
  rw [ReachCertificate.exact]
  constructor
  · rintro ⟨p,_⟩; exact ⟨p⟩
  · rintro ⟨p⟩; exact ⟨p,p.all_permitted⟩

end TypedWhy
