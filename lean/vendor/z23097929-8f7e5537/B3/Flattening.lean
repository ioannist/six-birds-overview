import B3.Packages
import B3.Causality

namespace B3
variable {S C E O : Type}
variable {env : Access.Environment} {world : Access.World}

/-- Exact local equations for an actually evaluated, source-gated event.
Clock and replay account are explicit parts of the semantic configuration. -/
def gatedStep (env : Access.Environment) (world : Access.World)
    (program : C → E → Access.Program (Outcome C O)) :
    Machine (C × Access.Used × Nat) E O := fun event cfg =>
  let (state, used, time) := cfg
  let r := Access.eval env world time (program state event) used
  match r.value with
  | .error f => .stop f
  | .ok (.stop f) => .stop f
  | .ok (.ok next out) => .ok (next,r.used,time+1) out

/-- An admission-conditioned semantic statement applies to the actual gateway
above. It must be discharged on the actual related states, not recorded as an
uninterpreted `adequate` flag. Resource checks can be part of program outcomes. -/
theorem gated_mixed_word
    (spec : Machine S E O) (program : C → E → Access.Program (Outcome C O))
    (R : S → (C × Access.Used × Nat) → Prop)
    (stepSim : LocalSimulation spec (gatedStep env world program) R)
    (s : S) (c : C × Access.Used × Nat) (initial : R s c) :
    ObservableFaithful spec (gatedStep env world program) s c :=
  simulation_faithful spec _ R stepSim s c initial

/-- Proof-only source ledgers at a stopped boundary are not decoded as runtime
working memory. The online session separately retains successful source uses
before a later failure. `gatedStep` is the observable semantic projection. -/
theorem gated_pure (step : Machine C E O) (event : E)
    (state : C) (used : Access.Used) (time : Nat) :
    gatedStep env world (fun c e => .pure (step e c)) event (state,used,time) =
      match step event state with
      | .stop f => .stop f
      | .ok c o => .ok (c,used,time+1) o := by
  cases hs : step event state <;> simp [gatedStep, Access.eval, hs]

end B3
