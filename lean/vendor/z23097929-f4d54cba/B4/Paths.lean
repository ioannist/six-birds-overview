import B4.Driver
import ParetoGeometry.Paths.Basic

/-! P13's unchanged dependent Path supplies identities and associativity.
B4 edges strengthen its abstract labels to executions on the same full boundary. -/
namespace B4

structure Edge (c : Context) (w : World) (s t : Session) where
  request : Request
  output : Output
  ready : s.fault = none
  success : (attempt c w s.tick s.live request).outcome = .ok output
  boundary : advance c w s request = t

abbrev Path (c : Context) (w : World) (s t : Session) := ParetoGeometry.Path (Edge c w) s t

namespace Edge

def construct (c : Context) (w : World) (s : Session) (r : Request) (o : Output)
    (hr : s.fault = none) (ho : (attempt c w s.tick s.live r).outcome = .ok o) :
    Edge c w s (advance c w s r) := ⟨r,o,hr,ho,rfl⟩

theorem target_ready {c : Context} {w : World} {s t : Session} (e : Edge c w s t) :
    t.fault = none := by
  rw [← e.boundary]
  simp [advance,e.ready,e.success,faultOf]

theorem history_step {c : Context} {w : World} {s t : Session} (e : Edge c w s t) :
    t.history = s.history ++ [stamp s e.request (attempt c w s.tick s.live e.request)] := by
  calc
    t.history = (advance c w s e.request).history :=
      (congrArg Session.history e.boundary).symm
    _ = s.history ++ [stamp s e.request (attempt c w s.tick s.live e.request)] := by
      simp [advance, e.ready]

end Edge

namespace Path

def requests {c : Context} {w : World} {s t : Session} : Path c w s t → List Request
  | .nil _ => []
  | .cons e p => e.request :: requests p

def events {c : Context} {w : World} {s t : Session} : Path c w s t → List Event :=
  ParetoGeometry.Path.events (fun {a b} e => [stamp a e.request (attempt c w a.tick a.live e.request)])

theorem requests_append {c : Context} {w : World} {s m t : Session}
    (p : Path c w s m) (q : Path c w m t) :
    requests (ParetoGeometry.Path.append p q) = requests p ++ requests q := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [requests,ParetoGeometry.Path.append,ih]

theorem actual {c : Context} {w : World} {s t : Session} (p : Path c w s t) :
    run c w s (requests p) = t := by
  induction p with
  | nil => rfl
  | cons e p ih => simpa only [requests,run,e.boundary] using ih

theorem history {c : Context} {w : World} {s t : Session} (p : Path c w s t) :
    t.history = s.history ++ events p := by
  induction p with
  | nil => simp [events,ParetoGeometry.Path.events]
  | cons e p ih =>
    rw [ih,e.history_step]
    simp [events,ParetoGeometry.Path.events,List.append_assoc]

theorem events_append {c : Context} {w : World} {s m t : Session}
    (p : Path c w s m) (q : Path c w m t) :
    events (ParetoGeometry.Path.append p q) = events p ++ events q :=
  ParetoGeometry.Path.events_append _ p q

/-- B4-T1.path: actual execution and unchanged P13 chronological concatenation. -/
theorem B4_T1_composition {c : Context} {w : World} {s m t : Session}
    (p : Path c w s m) (q : Path c w m t) :
    run c w s (requests p ++ requests q) = t ∧
    t.history = s.history ++ events p ++ events q := by
  constructor
  · rw [B4_T1_run_append,actual p,actual q]
  · rw [history q,history p,List.append_assoc]

end Path
end B4
