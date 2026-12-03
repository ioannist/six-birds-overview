import B4.PathRealization
import B4.Convolution
import B4.BudgetTransport
import B4.Laboratory

/-! Same actual laboratory, different projections. No global path optimizer or
new receipt/holonomy programme is claimed in Phase 2. -/
namespace B4.OrderCosts
open ParetoGeometry
open B4.Stationary

def base (u : Bool) : Summary := ⟨.base,u,{},{},false⟩
def installed (u : Bool) (k : Kind) : Summary :=
  { base u with panel := (match k with
      | .sensor1 => .sensor1 | .sensor2 => .sensor2 | .inference => .licensed) }
def done (once u v : Bool) (k : Kind) : Summary :=
  { base u with
    panel := (.goal (Laboratory.target u v)),
    consumed := (if once then ({} : Mask).set k.slot else ({} : Mask)) }
def rolled (once u : Bool) (k : Kind) : Summary :=
  { base u with consumed := (if once then ({} : Mask).set k.slot else ({} : Mask)) }

def installEdge (once u v : Bool) (k : Kind) :
    SummaryEdge (Laboratory.context once) (Laboratory.fixture u v) (base u) (installed u k) := by
  refine ⟨⟨.base,.install k,false⟩,.ack (.install k),?_,?_⟩ <;>
    cases once <;> cases u <;> cases v <;> cases k <;> decide

def decideEdge (once u v : Bool) (k : Kind) :
    SummaryEdge (Laboratory.context once) (Laboratory.fixture u v) (installed u k) (done once u v k) := by
  refine ⟨⟨k.mode,.decide,false⟩,.bit (Laboratory.target u v),?_,?_⟩ <;>
    cases once <;> cases u <;> cases v <;> cases k <;> decide

def rollbackEdge (once u v : Bool) (k : Kind) :
    SummaryEdge (Laboratory.context once) (Laboratory.fixture u v) (done once u v k) (rolled once u k) := by
  refine ⟨⟨.goal,.rollback,false⟩,.ack .rollback,?_,?_⟩ <;>
    cases once <;> cases u <;> cases v <;> cases k <;> decide

def route (once u v : Bool) (k : Kind) :
    QPath (Laboratory.context once) (Laboratory.fixture u v) (base u) (done once u v k) :=
  .cons (installEdge once u v k) (.cons (decideEdge once u v k) (.nil _))

def cycle (once u v : Bool) (k : Kind) :
    QPath (Laboratory.context once) (Laboratory.fixture u v) (base u) (rolled once u k) :=
  Path.append (route once u v k) (.cons (rollbackEdge once u v k) (.nil _))

theorem B4_T2_cycle (u v : Bool) :
    Enablement.SameClass (SummaryEdge (Laboratory.context false) (Laboratory.fixture u v))
      (base u) (done false u v .sensor1) := by
  constructor
  · exact Enablement.path_reaches _ (route false u v .sensor1)
  · exact Enablement.path_reaches _ (.cons (rollbackEdge false u v .sensor1) (.nil _))

theorem base_ne_goal (u v : Bool) : base u ≠ done false u v .sensor1 := by
  cases u <;> cases v <;> decide

theorem positive_cycle_cost (u v : Bool) :
    Stationary.pathCharge (cycle false u v .sensor1) = ⟨3,1,19,1⟩ := by
  cases u <;> cases v <;> decide

theorem B4_T2_not_antisymmetric (u v : Bool) :
    ¬ (∀ s t : Summary,
      Enablement.Reach (SummaryEdge (Laboratory.context false) (Laboratory.fixture u v)) s t →
      Enablement.Reach (SummaryEdge (Laboratory.context false) (Laboratory.fixture u v)) t s → s=t) := by
  intro h
  exact base_ne_goal u v (h _ _ (B4_T2_cycle u v).1 (B4_T2_cycle u v).2)

theorem B4_T2_oneshot_no_return (u v : Bool) :
    ¬ Enablement.Reach (SummaryEdge (Laboratory.context true) (Laboratory.fixture u v))
      (rolled true u .sensor1) (base u) := by
  intro h
  obtain ⟨p⟩ := Enablement.reaches_path _ h
  have hp := Stationary.path_consumed p .sensor1 (by rfl)
  simp [base,Mask.get] at hp

theorem oneshot_public_return (u : Bool) : (rolled true u .sensor1).panel=(base u).panel := rfl

def quote (k : Kind) : Charge := match k with
  | .sensor1 | .sensor2 => ⟨2,0,17,1⟩
  | .inference => ⟨0,2,23,1⟩

theorem B4_T3_actual_route_quote (once u v : Bool) (k : Kind) :
    Stationary.pathCharge (route once u v k) = quote k := by
  cases once <;> cases u <;> cases v <;> cases k <;> decide

/-- Run the summary witness from the actual canonical initial session. -/
def actualAlternative (once u v : Bool) (k : Kind) :
    Lifted (route once u v k) (Laboratory.initial u) :=
  liftPath (Laboratory.all_released once) (route once u v k) (Laboratory.initial u) rfl rfl

theorem B4_T3_lifted_alternative (once u v : Bool) (k : Kind) :
    B4.pathCharge (actualAlternative once u v k).path = quote k := by
  rw [actualAlternative,B4_T3_lift_charge,B4_T3_actual_route_quote]

theorem alternative_decision (once u v : Bool) (k : Kind) :
    (actualAlternative once u v k).finish.live.decision = some (Laboratory.target u v) := by
  rw [(actualAlternative once u v k).endpoint]
  rfl

theorem incompatible_sensor_inference_middle (u : Bool) : installed u .sensor1 ≠ installed u .inference := by
  cases u <;> decide

theorem routes_incomparable :
    ¬ Charge.LE (quote .sensor1) (quote .inference) ∧
    ¬ Charge.LE (quote .inference) (quote .sensor1) := by decide

theorem equal_full_route_vectors : quote .sensor1=quote .sensor2 := rfl

def alternatives : List Kind := [.sensor1,.sensor2,.inference]
def routeContext : CandidateContext Kind Charge := ⟨fun _=>True,fun _=>True,fun _=>True,quote⟩
instance : DecidablePred routeContext.Feasible := fun _ => isTrue ⟨trivial,trivial,trivial⟩

theorem alternatives_coverage : CatalogCoverage routeContext.valid alternatives := by
  constructor
  · intro a h; trivial
  · intro a h; cases a <;> simp [alternatives]

theorem B4_T3_route_front (k : Kind) :
    Front.Efficient Charge.algebra.toCostOrder routeContext alternatives k := by
  refine ⟨?_,⟨trivial,trivial,trivial⟩,?_⟩
  · cases k <;> simp [alternatives]
  · intro b hb hf hd
    cases k <;> cases b <;> simp [routeContext,quote,Charge.algebra,Charge.LE,CostOrder.Strict] at hd

theorem three_candidates (k : Kind) : k ∈ Fronts.normalize routeContext alternatives :=
  (Fronts.B4_T3_normalize routeContext alternatives k).2 (B4_T3_route_front k)

theorem two_value_characterization (b : Charge) :
    Fronts.ValueFront routeContext alternatives b ↔ b=quote .sensor1 ∨ b=quote .inference := by
  constructor
  · rintro ⟨a,ha,hb⟩
    cases a with
    | sensor1 => exact Or.inl hb.symm
    | sensor2 => exact Or.inl hb.symm
    | inference => exact Or.inr hb.symm
  · intro h; rcases h with h | h
    · exact ⟨.sensor1,B4_T3_route_front _,h.symm⟩
    · exact ⟨.inference,B4_T3_route_front _,h.symm⟩

theorem route_budget_characterization (b : Charge) :
    Fronts.Budget routeContext alternatives b ↔
      Charge.LE (quote .sensor1) b ∨ Charge.LE (quote .inference) b := by
  constructor
  · rintro ⟨a,ha,hb⟩
    cases a with
    | sensor1 => exact Or.inl hb
    | sensor2 => exact Or.inl hb
    | inference => exact Or.inr hb
  · intro h; rcases h with h | h
    · exact ⟨.sensor1,⟨by simp [alternatives],trivial,trivial,trivial⟩,h⟩
    · exact ⟨.inference,⟨by simp [alternatives],trivial,trivial,trivial⟩,h⟩

/-- This is a covered two-event grammar, not an all-path search result. -/
theorem missing_inference : ¬ CatalogCoverage routeContext.valid [.sensor1,.sensor2] :=
  Fronts.missing_candidate routeContext _ .inference trivial (by decide)

/-- Two equal-vector paths are distinct because their first installed source version differs. -/
theorem parallel_requests_differ :
    Laboratory.route .sensor1 ≠ Laboratory.route .sensor2 := by decide

set_option maxHeartbeats 0 in
theorem two_event_goal_coverage (once u v : Bool) (r₁ r₂ : Request)
    (h : (run (Laboratory.context once) (Laboratory.fixture u v)
      (Laboratory.initial u) [r₁,r₂]).fault = none ∧
      (run (Laboratory.context once) (Laboratory.fixture u v)
      (Laboratory.initial u) [r₁,r₂]).live.mode = .goal) :
    ([r₁,r₂] = Laboratory.route .sensor1 ∧
      (run (Laboratory.context once) (Laboratory.fixture u v)
        (Laboratory.initial u) [r₁,r₂]).gross = quote .sensor1) ∨
    ([r₁,r₂] = Laboratory.route .sensor2 ∧
      (run (Laboratory.context once) (Laboratory.fixture u v)
        (Laboratory.initial u) [r₁,r₂]).gross = quote .sensor2) ∨
    ([r₁,r₂] = Laboratory.route .inference ∧
      (run (Laboratory.context once) (Laboratory.fixture u v)
        (Laboratory.initial u) [r₁,r₂]).gross = quote .inference) := by
  rcases r₁ with ⟨m₁,v₁,g₁⟩
  rcases r₂ with ⟨m₂,v₂,g₂⟩
  cases v₁ <;> cases v₂ <;>
    all_goals (try (cases ‹Kind›))
  all_goals (try (cases ‹Kind›))
  all_goals cases once <;> cases u <;> cases v <;>
    cases m₁ <;> cases g₁ <;> cases m₂ <;> cases g₂ <;>
    (revert h; decide)

end B4.OrderCosts
