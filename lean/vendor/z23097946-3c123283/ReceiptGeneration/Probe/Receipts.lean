import ReceiptGeneration.Probe.Utility

namespace ReceiptGeneration.Probe

inductive HistoryEvent where
  | acquired (action : Action) (source : SourceRef)
  | formed (event : FormationEvent)
  deriving DecidableEq

def routeHistory {r : Regime} (route : Route r) : List HistoryEvent :=
  route.actions.map fun a => .acquired a (actionSource a)

/-- The packet is indexed by the actual regime, route, code and old history.
No constructor claims physical execution, independent calibration or P7 credit. -/
structure ProbeReceipt {r : Regime} (route : Route r) {s : ProbeSort} (p : Code s)
    (subject : Nat) (inherited : List HistoryEvent) where
  run : RouteRun route p
  history : List HistoryEvent
  bound : history = inherited ++ routeHistory route ++
    (buildHistory (environment r route.endpoint) p []).map HistoryEvent.formed

def receipt {r : Regime} (route : Route r) {s : ProbeSort} {p : Code s}
    (d : Build (environment r route.endpoint) p) (subject : Nat) (H : List HistoryEvent) :
    ProbeReceipt route p subject H :=
  ⟨makeRouteRun route d,H ++ routeHistory route ++
    (buildHistory (environment r route.endpoint) p []).map HistoryEvent.formed,rfl⟩

theorem receipt_history_prefix {r : Regime} {route : Route r} {s : ProbeSort} {p : Code s}
    {subject : Nat} {H : List HistoryEvent} (pck : ProbeReceipt route p subject H) :
    ∃ suffix, pck.history = H ++ suffix := by
  refine ⟨routeHistory route ++
    (buildHistory (environment r route.endpoint) p []).map HistoryEvent.formed,?_⟩
  rw [pck.bound,List.append_assoc]

theorem receipt_value {r : Regime} {route : Route r} {s : ProbeSort} {p : Code s}
    {subject : Nat} {H : List HistoryEvent} (pck : ProbeReceipt route p subject H) (z : Input) :
    (pck.run.runs z).value = denote p z := by
  have h := pck.run.executed z
  rw [(RG_T5_eval _ p z pck.run.build.allowed).1] at h
  have he := Option.some.inj h
  rw [← he]
  exact execute_value _ p z

/-- Same hidden-bit semantics, different actual source versions and acquisition histories. -/
theorem carried_acquired_equal_value (z : Input) :
    (execute carriedEnvironment Code.sensorY z).value =
    (execute acquiredEnvironment Code.sensorY z).value := rfl

theorem carried_acquired_distinct_sources :
    sourceOf carriedEnvironment .sensorY ≠ sourceOf acquiredEnvironment .sensorY := by decide

end ReceiptGeneration.Probe
