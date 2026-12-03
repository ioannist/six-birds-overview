import ReceiptGeneration.Probe.Catalog

namespace ReceiptGeneration.Probe

inductive Regime where
  | old | carried | acquire
  deriving DecidableEq, Repr

inductive InstallState where
  | old | sensor | copied
  deriving DecidableEq, Repr

inductive Action where
  | installY | installCopy
  deriving DecidableEq, Repr

def actionSource : Action → SourceRef
  | .installY => acquiredSource
  | .installCopy => copiedSource

def next (r : Regime) (s : InstallState) (a : Action) : Option InstallState :=
  match r,s,a with
  | .acquire,.old,.installY => some .sensor
  | .acquire,.old,.installCopy => some .copied
  | _,_,_ => none

def runActions (r : Regime) : InstallState → List Action → Option InstallState
  | s,[] => some s
  | s,a::as => (next r s a).bind (fun t => runActions r t as)

def environment (r : Regime) (s : InstallState) : Environment :=
  match r,s with
  | .carried,_ => carriedEnvironment
  | .acquire,.sensor => acquiredEnvironment
  | .acquire,.copied => copiedEnvironment
  | _,_ => oldEnvironment

structure Route (r : Regime) where
  actions : List Action
  endpoint : InstallState
  checked : runActions r .old actions = some endpoint

def idleRoute (r : Regime) : Route r := ⟨[],.old,rfl⟩
def sensorRoute : Route .acquire := ⟨[.installY],.sensor,rfl⟩
def copyRoute : Route .acquire := ⟨[.installCopy],.copied,rfl⟩

def routes : (r : Regime) → List (Route r)
  | .old => [idleRoute .old]
  | .carried => [idleRoute .carried]
  | .acquire => [idleRoute .acquire,sensorRoute,copyRoute]

theorem no_terminal_step (r : Regime) (a : Action) :
    next r .sensor a = none ∧ next r .copied a = none := by
  cases r <;> cases a <;> exact ⟨rfl,rfl⟩

theorem run_actions_length {r : Regime} {s : InstallState} {as : List Action}
    (h : runActions r .old as = some s) : as.length ≤ 1 := by
  cases as with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b bs =>
      cases r <;> cases a <;> cases b <;> simp [runActions,next] at h

theorem route_complete (r : Regime) (p : Route r) : p ∈ routes r := by
  cases p with
  | mk as s h =>
      cases as with
      | nil =>
          simp only [runActions,Option.some.injEq] at h
          subst s
          cases r <;> simp [routes,idleRoute]
      | cons a rest =>
          cases rest with
          | nil =>
              cases r <;> cases a <;> simp [runActions,next] at h
              all_goals subst s <;> simp [routes,sensorRoute,copyRoute]
          | cons b bs =>
              cases r <;> cases a <;> cases b <;> simp [runActions,next] at h

def CanBuild (r : Regime) {s : ProbeSort} (f : Input → Value s) : Prop :=
  ∃ route : Route r, ∃ p : Code s,
    Nonempty (Build (environment r route.endpoint) p) ∧ ∀ z, denote p z = f z

def NecessaryAcquisition (r : Regime) {s : ProbeSort} (f : Input → Value s) : Prop :=
  CanBuild r f ∧
  ∀ (route : Route r) (p : Code s),
    Nonempty (Build (environment r route.endpoint) p) →
    (∀ z, denote p z = f z) → route.actions ≠ []

theorem zero_route_endpoint {r : Regime} (p : Route r) (h : p.actions = []) :
    p.endpoint = .old := by
  have hp := p.checked
  rw [h] at hp
  exact (Option.some.inj hp).symm

/-- Necessity quantifies over ALL legal routes and ALL admitted syntax. -/
theorem strict_requires_acquisition {s : ProbeSort} {f : Input → Value s}
    (possible : CanBuild .acquire f) (strict : ¬ PostSem publicValue f) :
    NecessaryAcquisition .acquire f := by
  refine ⟨possible,?_⟩
  intro r p hb hp hz
  have he := zero_route_endpoint r hz
  obtain ⟨d⟩ := hb
  have noY : (environment Regime.acquire r.endpoint).ySource = none := by
    simp [environment,he,oldEnvironment]
  have post := old_build_post d noY
  have eq : denote p = f := funext hp
  rw [eq] at post
  exact strict post

theorem necessary_acquire_iff (f : Input → Bool) :
    NecessaryAcquisition (s := .bit) .acquire f ↔
      CanBuild (s := .bit) .acquire f ∧ ¬ PostSem publicValue f := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro post
    have inv : ∀ z z', Agree oldEnvironment z z' → f z = f z' :=
      fun z z' hz => (fiberConstant_iff_post publicValue f).mpr post z z' hz.1
    obtain ⟨p,_,ha,he⟩ := bit_synthesis oldEnvironment f inv
    exact h.2 (idleRoute .acquire) p ⟨Build.ofAllowed oldEnvironment p ha⟩ he rfl
  · rintro ⟨possible,strict⟩
    exact strict_requires_acquisition possible strict

theorem sensor_is_necessary :
    NecessaryAcquisition (s := .bit) .acquire (fun z : Input => z.y) := by
  apply strict_requires_acquisition
  · exact ⟨sensorRoute,Code.sensorY,⟨Build.sensorY rfl⟩,fun _ => rfl⟩
  · exact hidden_strict

theorem carried_is_not_necessary :
    ¬ NecessaryAcquisition (s := .bit) .carried (fun z : Input => z.y) := by
  intro h
  exact h.2 (idleRoute .carried) Code.sensorY ⟨Build.sensorY rfl⟩ (fun _ => rfl) rfl

theorem raw_x_not_possible (r : Regime) :
    ¬ CanBuild (s := .bit) r (fun z : Input => z.x) := by
  rintro ⟨route,p,⟨d⟩,he⟩
  exact no_raw_x d he

theorem impossible_not_necessary (r : Regime) {s : ProbeSort} (f : Input → Value s)
    (h : ¬ CanBuild r f) : ¬ NecessaryAcquisition r f := fun n => h n.1

theorem RG_T5_purchase :
    (copyRoute.actions ≠ [] ∧ Nonempty (Build copiedEnvironment Code.publicCopy) ∧
      PostSem publicValue (denote Code.publicCopy)) ∧
    (Nonempty (Build carriedEnvironment Code.sensorY) ∧
      ¬ PostSem publicValue (denote Code.sensorY) ∧
      (idleRoute Regime.carried).actions = []) := by
  refine ⟨⟨by decide,⟨Build.publicCopy rfl⟩,?_⟩,⟨⟨Build.sensorY rfl⟩,hidden_strict,rfl⟩⟩
  exact ⟨fun z => z.val,fun _ => rfl⟩

structure RouteRun {r : Regime} (route : Route r) {s : ProbeSort} (p : Code s) where
  build : Build (environment r route.endpoint) p
  runs : Input → Run s
  executed : ∀ z, eval (environment r route.endpoint) p z = some (runs z)

def makeRouteRun {r : Regime} (route : Route r) {s : ProbeSort} {p : Code s}
    (d : Build (environment r route.endpoint) p) : RouteRun route p :=
  ⟨d,execute (environment r route.endpoint) p,fun z => (RG_T5_eval _ _ z d.allowed).1⟩

/-- Actual source/permission/run binding, including the two independent costs.
The other operational counters remain outside this two-coordinate price. -/
theorem RG_T9_routes {r : Regime} (route : Route r) {s : ProbeSort} {p : Code s}
    (d : Build (environment r route.endpoint) p) :
    route ∈ routes r ∧ route.actions.length ≤ 1 ∧
    ∀ z, eval (environment r route.endpoint) p z =
      some ((makeRouteRun route d).runs z) ∧
      traceQueries ((makeRouteRun route d).runs z).trace = queryCount p := by
  refine ⟨route_complete r route,run_actions_length route.checked,?_⟩
  intro z
  exact ⟨(makeRouteRun route d).executed z,execute_queries _ p z⟩

/-- Semantic coverage retains the SAME route; no more-expensive route is
silently substituted. The synthesized program need not preserve runtime. -/
theorem route_catalog_coverage {r : Regime} (route : Route r) {p : Code .bit}
    (d : Build (environment r route.endpoint) p) :
    route ∈ routes r ∧ ∃ q ∈ bitCatalog (environment r route.endpoint),
      Nonempty (Build (environment r route.endpoint) q) ∧
      ∀ z, denote q z = denote p z :=
  ⟨route_complete r route,RG_T9_coverage d⟩

end ReceiptGeneration.Probe
