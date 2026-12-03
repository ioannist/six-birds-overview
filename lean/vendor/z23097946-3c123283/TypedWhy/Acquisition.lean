import TypedWhy.Routes.Reachability
namespace TypedWhy
universe u v

theorem unpaid_reach_equivalence {S : Type u} (G : RouteGraph S) (s : S) (goal : S → Prop) :
    ReachableGoal (restrictGraph G (unpaidEdges G)) s goal ↔ FreeReachableGoal G s goal := by
  constructor
  · rintro ⟨t,ht,⟨p⟩⟩
    exact ⟨t,ht,p.forgetRestriction,(Path.unpaid_iff _).mp p.forgotten_permitted⟩
  · rintro ⟨t,ht,p,hp⟩
    exact ⟨t,ht,⟨p.toRestriction ((Path.unpaid_iff p).mpr hp)⟩⟩

/-- Nonvacuity is retained in both sides; no route is assumed to be a purchase. -/
theorem TW_T3_necessity {S : Type u} (G : RouteGraph S) (s : S) (goal : S → Prop) :
    NecessaryAcquisition G s goal ↔
      ReachableGoal G s goal ∧ ¬ ReachableGoal (restrictGraph G (unpaidEdges G)) s goal := by
  rw [unpaid_reach_equivalence]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rintro ⟨t,ht,p,hp⟩
    have := h.2 t p ht
    simp_all
  · rintro ⟨hr,hfree⟩
    refine ⟨hr,?_⟩
    intro t p ht
    cases hp : p.acquired with
    | true => rfl
    | false => exact False.elim (hfree ⟨t,ht,p,hp⟩)

inductive AcquisitionResult {S : Type u} (G : RouteGraph.{u, v} S) (s : S)
    (goal : S → Bool) : Type (max u v) where
  | unavailable (C : ReachCertificate G (allEdges G) s)
      (noGoal : ∀ t, C.contains t = true → goal t = false)
  | free (t : S) (target : goal t = true) (path : Path G s t) (unpaid : path.acquired = false)
  | necessary (t : S) (target : goal t = true) (path : Path G s t)
      (exclusion : ReachCertificate G (unpaidEdges G) s)
      (noFree : ∀ z, exclusion.contains z = true → goal z = false)
      (proof : NecessaryAcquisition G s (fun z => goal z = true))

def decideAcquisition {S : Type u} (G : RouteGraph S) (F : FiniteRouteGraph G)
    (s : S) (goal : S → Bool) : AcquisitionResult G s goal := by
  match reachableGoalCheck G F (allEdges G) s goal with
  | .excluded C h => exact .unavailable C h
  | .found t ht p _ =>
    match reachableGoalCheck G F (unpaidEdges G) s goal with
    | .found z hz q hq => exact .free z hz q ((Path.unpaid_iff q).mp hq)
    | .excluded C hc =>
      refine .necessary t ht p C hc ?_
      refine (TW_T3_necessity G s _).mpr ⟨⟨t,ht,⟨p⟩⟩,?_⟩
      intro hr
      obtain ⟨z,hz,q,hq⟩ := (unpaid_reach_equivalence G s _).mp hr
      have reached := (C.exact z).mpr ⟨q,(Path.unpaid_iff q).mpr hq⟩
      have := hc z reached
      simp_all

theorem identity_defeats_necessity {S : Type u} (G : RouteGraph S) (s : S)
    (goal : S → Prop) (hs : goal s) : ¬ NecessaryAcquisition G s goal := by
  intro h
  have := h.2 s (.nil s) hs
  simp [Path.acquired] at this

theorem impossible_not_necessary {S : Type u} (G : RouteGraph S) (s : S)
    (goal : S → Prop) (h : ¬ ReachableGoal G s goal) : ¬ NecessaryAcquisition G s goal :=
  fun hn => h hn.1

end TypedWhy
