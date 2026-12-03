import B4.Order
import B4.CostGeometry

/-! Connect order/cost paths to the actual Phase 1 driver in both directions. -/
namespace B4.Path

/-- Construct a successful path from an actually ready finite execution. No route
is invented from another run's success. -/
def ofRun (c : Context) (w : World) (s : Session) (rs : List Request)
    (hs : s.fault=none) (hf : (run c w s rs).fault=none) :
    B4.Path c w s (run c w s rs) :=
  match rs with
  | [] => .nil s
  | r :: rs => by
    cases ho : (attempt c w s.tick s.live r).outcome with
    | error f =>
      have hz : (advance c w s r).fault = some f := by simp [advance,hs,ho,faultOf]
      have he := B4_T1_stopped c w (advance c w s r) rs f hz
      have hh : (run c w (advance c w s r) rs).fault=none := by simpa [run] using hf
      rw [he,hz] at hh
      contradiction
    | ok o =>
      let e := Edge.construct c w s r o hs ho
      have hf' : (run c w (advance c w s r) rs).fault = none := by simpa [run] using hf
      exact .cons e (ofRun c w (advance c w s r) rs e.target_ready hf')

theorem tick {c : Context} {w : World} {s t : Session} (p : B4.Path c w s t) :
    t.tick = s.tick + ParetoGeometry.Path.length p := by
  induction p with
  | nil => simp [ParetoGeometry.Path.length]
  | cons e p ih =>
    have hm := congrArg Session.tick e.boundary
    simp [advance, e.ready] at hm
    simp [ParetoGeometry.Path.length]
    omega

theorem length_zero_endpoints {c : Context} {w : World} {s t : Session}
    (p : B4.Path c w s t) (h : ParetoGeometry.Path.length p=0) : s=t := by
  cases p with
  | nil => rfl
  | cons e p => simp [ParetoGeometry.Path.length] at h

/-- Unlike the live-state quotient, the actual clocked-session graph has no
nonempty cycle: every successful edge appends one new event. -/
theorem full_session_antisymm {c : Context} {w : World} {s t : Session}
    (p : B4.Path c w s t) (q : B4.Path c w t s) : s=t := by
  have hp := tick p
  have hq := tick q
  apply length_zero_endpoints p
  omega

end B4.Path

namespace B4.Edge

theorem target_wf {c : Context} {w : World} {s t : Session}
    (e : Edge c w s t) (hw : s.live.WellFormed) : t.live.WellFormed := by
  rw [← e.boundary]
  exact advance_invariant c w s e.request hw

theorem target_credit_none {c : Context} {w : World} {s t : Session}
    (e : Edge c w s t) (hc : s.live.credit=none) : t.live.credit=none := by
  rw [← e.boundary]
  simp only [advance,e.ready]
  exact attempt_credit_none c w s.tick s.live e.request hc

end B4.Edge

namespace B4.Stationary

/-- Actual-path projection using inherited complete-boundary edge comparison. -/
def projectPath {c : Context} (hr : AllReleased c.environment) {w : World}
    {s t : Session} (p : B4.Path c w s t)
    (hw : s.live.WellFormed) (hc : s.live.credit=none) :
    QPath c w (project s.live) (project t.live) :=
  match p with
  | .nil _ => .nil _
  | .cons e p => .cons (projectEdge hr e hw hc)
      (projectPath hr p (e.target_wf hw) (e.target_credit_none hc))

theorem projectEdge_charge {c : Context} (hr : AllReleased c.environment) {w : World}
    {s t : Session} (e : B4.Edge c w s t)
    (hw : s.live.WellFormed) (hc : s.live.credit=none) :
    edgeCharge (projectEdge hr e hw hc) = B4.edgeCharge e := by
  unfold edgeCharge B4.edgeCharge
  change (attempt c w 0 (inflate (project s.live)) e.request).charge = _
  rw [← B4_T1_summary_step c hr w s e.request hw hc]

theorem B4_T3_project_charge {c : Context} (hr : AllReleased c.environment) {w : World}
    {s t : Session} (p : B4.Path c w s t)
    (hw : s.live.WellFormed) (hc : s.live.credit=none) :
    pathCharge (projectPath hr p hw hc) = B4.pathCharge p := by
  revert hw hc
  induction p with
  | nil => intro hw hc; rfl
  | cons e p ih =>
    intro hw hc
    change (edgeCharge (projectEdge hr e hw hc)).add
      (pathCharge (projectPath hr p (e.target_wf hw) (e.target_credit_none hc))) =
      (B4.edgeCharge e).add (B4.pathCharge p)
    rw [projectEdge_charge hr e hw hc,ih (e.target_wf hw) (e.target_credit_none hc)]

/-- Semantic reachability on the finite summary means a real continuation from
ANY matching ready full session, not one with a fabricated past. -/
theorem B4_T2_reach_lift {c : Context} (hr : AllReleased c.environment) {w : World}
    {q q' : Summary} (h : Enablement.Reach (SummaryEdge c w) q q')
    (s : Session) (hs : s.live=inflate q) (hf : s.fault=none) :
    ∃ t, Nonempty (B4.Path c w s t) ∧ t.live=inflate q' ∧ t.fault=none := by
  obtain ⟨p⟩ := Enablement.reaches_path (SummaryEdge c w) h
  let v := liftPath hr p s hs hf
  exact ⟨v.finish,⟨v.path⟩,v.endpoint,v.ready⟩

theorem B4_T2_reach_project {c : Context} (hr : AllReleased c.environment) {w : World}
    {s t : Session} (p : B4.Path c w s t)
    (hw : s.live.WellFormed) (hc : s.live.credit=none) :
    Enablement.Reach (SummaryEdge c w) (project s.live) (project t.live) :=
  Enablement.path_reaches _ (projectPath hr p hw hc)

theorem edge_consumed {c : Context} {w : World} {q q' : Summary}
    (e : SummaryEdge c w q q') : q.consumed.Extends q'.consumed := by
  rw [← e.endpoint]
  change (inflate q).consumed.Extends (attempt c w 0 (inflate q) e.request).live.consumed
  exact B4_T1_consumed c w 0 (inflate q) e.request

theorem path_consumed {c : Context} {w : World} {q q' : Summary} (p : QPath c w q q') :
    q.consumed.Extends q'.consumed := by
  induction p with
  | nil => exact Mask.extends_refl _
  | cons e p ih => exact Mask.extends_trans (edge_consumed e) ih

end B4.Stationary
