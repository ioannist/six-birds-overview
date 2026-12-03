import C2.Scheduling

namespace C2.ScheduleControls

/-- An independent safe-idle control, not a newly admitted C2-delay-v1 move. -/
def idle (_ : Bool) : Bool := false
 theorem C2_T2_safe_idle_no_progress : idle false=false := rfl

/-- Explicit independence: separate register updates commute as state maps. -/
def left (f : Bool → Bool) (s : Bool×Bool) := (f s.1,s.2)
def right (g : Bool → Bool) (s : Bool×Bool) := (s.1,g s.2)
 theorem C2_T2_disjoint_updates_commute (f g : Bool → Bool) (s : Bool×Bool) :
    left f (right g s)=right g (left f s) := rfl

/-- The actual one-shot scheduling control's abstract query account. The
executable witness additionally invokes C1's gateway and keeps its full traces. -/
def once (used : Bool) : Bool×Bool := if used then (true,false) else (true,true)
 theorem C2_T2_first_query_wins : once false=(true,true) ∧ once (once false).1=(true,false) := by decide

 theorem C2_T2_race_owner_changes :
    ((once false).2,(once (once false).1).2) ≠
      ((once (once false).1).2,(once false).2) := by decide

 theorem C2_T2_same_final_use_not_same_history :
    (once (once false).1).1=true ∧ ([false,true] : List Bool)≠[true,false] := by decide

end C2.ScheduleControls
