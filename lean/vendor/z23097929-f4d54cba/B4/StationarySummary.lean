import B4.Paths
import Mathlib.Data.List.Nodup

namespace B4.Stationary

inductive Panel where
  | base | sensor1 | sensor2 | licensed | goal (b : Bool)
  deriving DecidableEq, Repr

def Panel.mode : Panel → Mode
  | .base => .base
  | .sensor1 => .sensor1
  | .sensor2 => .sensor2
  | .licensed => .licensed
  | .goal _ => .goal

def Panel.decision : Panel → Option Bool
  | .goal b => some b
  | _ => none

structure Summary where
  panel : Panel
  «public» : Bool
  consumed : Mask
  authority : Rights
  regime : Bool
  deriving DecidableEq, Repr

/-- Primary stationary comparison has no hard balance. Any balance affecting a
future step requires an additional bounded live coordinate, not this projection. -/
def inflate (q : Summary) : Live :=
  ⟨q.panel.mode,q.«public»,q.panel.decision,expectedBlob q.panel.mode,
    q.consumed,q.authority,q.regime,none⟩

def project (s : Live) : Summary :=
  ⟨match s.mode with
    | .base => .base | .sensor1 => .sensor1 | .sensor2 => .sensor2
    | .licensed => .licensed | .goal => .goal (s.decision.getD false),
    s.«public»,s.consumed,s.authority,s.regime⟩

theorem inflate_wf (q : Summary) : (inflate q).WellFormed := by
  cases q with
  | mk p u m a r => cases p <;> simp [inflate, Live.WellFormed, Panel.mode, Panel.decision]

@[simp] theorem project_inflate (q : Summary) : project (inflate q) = q := by
  cases q with
  | mk p u m a r => cases p <;> rfl

theorem inflate_project (s : Live) (h : s.WellFormed) (hc : s.credit = none) :
    inflate (project s) = s := by
  cases s with
  | mk m u d b used auth regime credit =>
    simp only [Live.WellFormed] at h
    rcases h with ⟨hb,hd⟩
    simp only at hc
    subst b; subst credit
    cases m <;> cases d <;>
      simp_all [project,inflate,Panel.mode,Panel.decision,expectedBlob,modeKind]

def panels : List Panel := [.base,.sensor1,.sensor2,.licensed,.goal false,.goal true]
def bools : List Bool := [false,true]
def masks : List Mask := bools.flatMap fun a => bools.flatMap fun b => bools.map fun c => ⟨a,b,c⟩
def rights : List Rights := bools.flatMap fun a => bools.flatMap fun b =>
  bools.flatMap fun c => bools.map fun d => ⟨a,b,c,d⟩
def states : List Summary := panels.flatMap fun p => bools.flatMap fun u =>
  masks.flatMap fun m => rights.flatMap fun a => bools.map fun r => ⟨p,u,m,a,r⟩

theorem bool_covered (b : Bool) : b ∈ bools := by cases b <;> simp [bools]
theorem panel_covered (p : Panel) : p ∈ panels := by
  cases p with
  | goal b => cases b <;> simp [panels]
  | base => simp [panels]
  | sensor1 => simp [panels]
  | sensor2 => simp [panels]
  | licensed => simp [panels]
theorem mask_covered (m : Mask) : m ∈ masks := by
  cases m with
  | mk a b c =>
    exact List.mem_flatMap.mpr ⟨a,bool_covered a,List.mem_flatMap.mpr
      ⟨b,bool_covered b,List.mem_map.mpr ⟨c,bool_covered c,rfl⟩⟩⟩
theorem rights_covered (a : Rights) : a ∈ rights := by
  cases a with
  | mk a b c d =>
    exact List.mem_flatMap.mpr ⟨a,bool_covered a,List.mem_flatMap.mpr
      ⟨b,bool_covered b,List.mem_flatMap.mpr ⟨c,bool_covered c,List.mem_map.mpr ⟨d,bool_covered d,rfl⟩⟩⟩⟩

theorem B4_T1_finite_coverage (s : Summary) : s ∈ states := by
  cases s with
  | mk p u m a r =>
    exact List.mem_flatMap.mpr ⟨p,panel_covered p,List.mem_flatMap.mpr
      ⟨u,bool_covered u,List.mem_flatMap.mpr ⟨m,mask_covered m,
        List.mem_flatMap.mpr ⟨a,rights_covered a,List.mem_map.mpr ⟨r,bool_covered r,rfl⟩⟩⟩⟩⟩

theorem finite_state_count : states.length = 3072 := by native_decide

theorem sum_map_const (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem finite_state_count_kernel : states.length = 3072 := by
  simp only [states, List.length_flatMap, List.length_map, sum_map_const]
  decide

theorem nodup_flatMap_fiber {α β : Type} (xs : List α) (f : α → List β)
    (g : β → α) (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hg : ∀ x y, y ∈ f x → g y = x) : (xs.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact hf
  · apply hx.imp
    intro x y hxy z hzx hzy
    exact hxy ((hg x z hzx).symm.trans (hg y z hzy))

theorem states_nodup_kernel : states.Nodup := by
  have hp : panels.Nodup := by decide
  have hb : bools.Nodup := by decide
  have hm : masks.Nodup := by decide
  have ha : rights.Nodup := by decide
  unfold states
  apply nodup_flatMap_fiber panels _ Summary.panel hp
  · intro p _
    apply nodup_flatMap_fiber bools _ Summary.«public» hb
    · intro u _
      apply nodup_flatMap_fiber masks _ Summary.consumed hm
      · intro m _
        apply nodup_flatMap_fiber rights _ Summary.authority ha
        · intro a _
          exact List.Nodup.map (by intro r r' h; exact congrArg Summary.regime h) hb
        · intro a q hq
          rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
          rfl
      · intro m q hq
        rcases List.mem_flatMap.mp hq with ⟨a, _, hq⟩
        rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
        rfl
    · intro u q hq
      rcases List.mem_flatMap.mp hq with ⟨m, _, hq⟩
      rcases List.mem_flatMap.mp hq with ⟨a, _, hq⟩
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      rfl
  · intro p q hq
    rcases List.mem_flatMap.mp hq with ⟨u, _, hq⟩
    rcases List.mem_flatMap.mp hq with ⟨m, _, hq⟩
    rcases List.mem_flatMap.mp hq with ⟨a, _, hq⟩
    rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
    rfl

structure SummaryEdge (c : Context) (w : World) (s t : Summary) where
  request : Request
  output : Output
  success : (attempt c w 0 (inflate s) request).outcome = .ok output
  endpoint : project (attempt c w 0 (inflate s) request).live = t

/-- Complete unstamped report equality, not merely an output projection. -/
theorem B4_T1_summary_step (c : Context) (hr : AllReleased c.environment)
    (w : World) (s : Session) (r : Request)
    (h : s.live.WellFormed) (hc : s.live.credit = none) :
    attempt c w s.tick s.live r = attempt c w 0 (inflate (project s.live)) r := by
  rw [inflate_project s.live h hc]
  exact B4_T1_stationary c hr w s.tick s.live r

/-- Lift an abstract edge from this actual boundary, not from a chosen unrelated
representative. Old journal/gross/tick become the actual new stamped record. -/
def liftEdge {c : Context} (hr : AllReleased c.environment) {w : World}
    {q q' : Summary} (e : SummaryEdge c w q q') (s : Session)
    (hs : s.live = inflate q) (hf : s.fault = none) :
    Edge c w s (advance c w s e.request) := by
  refine Edge.construct c w s e.request e.output hf ?_
  rw [hs,B4_T1_stationary c hr w s.tick]
  exact e.success

theorem liftEdge_endpoint {c : Context} (hr : AllReleased c.environment) {w : World}
    {q q' : Summary} (e : SummaryEdge c w q q') (s : Session)
    (hs : s.live = inflate q) (hf : s.fault = none) :
    (advance c w s e.request).live = inflate q' := by
  have ha : attempt c w s.tick s.live e.request = attempt c w 0 (inflate q) e.request := by
    rw [hs,B4_T1_stationary c hr w s.tick]
  have hw := B4_T1_invariant c w 0 (inflate q) e.request (inflate_wf q)
  have hc := attempt_credit_none c w 0 (inflate q) e.request rfl
  have hi := inflate_project (attempt c w 0 (inflate q) e.request).live hw hc
  rw [e.endpoint] at hi
  simp [advance,hf,ha,← hi]

abbrev QPath (c : Context) (w : World) (q q' : Summary) :=
  ParetoGeometry.Path (SummaryEdge c w) q q'

structure Lifted {c : Context} {w : World} {q q' : Summary}
    (p : QPath c w q q') (s : Session) where
  finish : Session
  path : B4.Path c w s finish
  endpoint : finish.live = inflate q'
  ready : finish.fault = none

/-- Constructive full-path lifting. The starting history and clock are arbitrary. -/
def liftPath {c : Context} (hr : AllReleased c.environment) {w : World}
    {q q' : Summary} (p : QPath c w q q') (s : Session)
    (hs : s.live = inflate q) (hf : s.fault = none) : Lifted p s :=
  match p with
  | .nil q => ⟨s, .nil s, hs, hf⟩
  | .cons e p =>
    let a := liftEdge hr e s hs hf
    let tail := liftPath hr p (advance c w s e.request)
      (liftEdge_endpoint hr e s hs hf) a.target_ready
    ⟨tail.finish, .cons a tail.path, tail.endpoint, tail.ready⟩

/-- Every actual successful full edge projects when its live boundary is canonical. -/
def projectEdge {c : Context} (hr : AllReleased c.environment) {w : World}
    {s t : Session} (e : Edge c w s t) (hw : s.live.WellFormed) (hc : s.live.credit=none) :
    SummaryEdge c w (project s.live) (project t.live) := by
  refine ⟨e.request,e.output,?_,?_⟩
  · rw [← B4_T1_summary_step c hr w s e.request hw hc]
    exact e.success
  · have ha := B4_T1_summary_step c hr w s e.request hw hc
    have hb := congrArg Session.live e.boundary
    calc
      project (attempt c w 0 (inflate (project s.live)) e.request).live =
          project (attempt c w s.tick s.live e.request).live :=
        congrArg (fun a => project a.live) ha.symm
      _ =
          project (advance c w s e.request).live := by simp [advance, e.ready]
      _ = project t.live := congrArg project hb

end B4.Stationary
