import B2.Adequacy
import B2.Activation

/-! B2-T5's execution bridge. `some none` means an executed undefined command;
outer `none` means refusal, and is NEVER identified with specification partiality.
The resource bound for a read query includes its final table read. -/
namespace B2.Runtime
open Stored

/-- Three grades: refused, semantically undefined, successfully reached state. -/
def Stop.result {σ : Signature} {n : Nat} : Stop σ n → Option (Option (Fin n))
  | .done x => some (some x)
  | .undefined _ _ => some none
  | .budget _ _ _ => none
  | .capability _ _ _ => none

/-- Internal semantics for every actual engine, NOT external target adequacy. -/
theorem Executes.semantic_sound {σ : Signature} {n : Nat}
    {engine : Engine} {t : Table σ n} {p : Policy σ} {env : Environment}
    {w : List σ.Command} {x : Fin n} {b : Nat} {r : Run σ n}
    (h : Executes engine t p env w x b r) :
    r.stop.semantic → r.stop.result = some (B2.run (system engine t) w x) := by
  induction h with
  | nil => intro _; rfl
  | budget => intro h; exact False.elim h
  | denied => intro h; exact False.elim h
  | undefined a w x b hc hp hu =>
    intro _
    have hs : (system engine t).step a x = none := hu
    simp [Stop.result, B2.run, hs]
  | step a w x y b r hc hp hy tail ih =>
    intro hsemantic
    have hs : (system engine t).step a x = some y := hy
    simpa only [B2.run_cons, hs, Option.bind_some] using ih hsemantic

/-- The actual function, with the Phase 2 sufficient-budget gate discharged. -/
theorem B2_T5_budgeted {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command) (x : Fin n) (b : Nat)
    (hg : Allowed p.allRequirements env) (hb : w.length * (σ.commands + n) ≤ b) :
    (execute engine t p env w x b).stop.result = some (B2.run (system engine t) w x) := by
  have he := B2_T4_execution engine t p env w x b
  exact he.semantic_sound (he.sufficient_budget hg hb)

/-- The returned state is used only in the done branch. A diagnostic state in a
failure never produces an observation. The read consumes the remaining budget. -/
def finishRead {σ : Signature} {n : Nat} (t : Table σ n) (p : Policy σ)
    (env : Environment) (i : σ.Observation) (r : Run σ n) :
    Except AdmissionIssue (Option (σ.Value i)) :=
  match r.stop with
  | .done x => (observe t p env i x r.remaining).map (fun probe => some probe.value)
  | .undefined _ _ => .ok none
  | .budget _ _ needed => .error (.insufficientBudget needed r.remaining)
  | .capability _ _ issue => .error issue

def readWord {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command)
    (x : Fin n) (i : σ.Observation) (b : Nat) : Except AdmissionIssue (Option (σ.Value i)) :=
  finishRead t p env i (execute engine t p env w x b)

/-- This postprocessing equation is independent of the specification. -/
theorem finishRead_correct {σ : Signature} {n : Nat} (t : Table σ n) (p : Policy σ)
    (env : Environment) (i : σ.Observation) (r : Run σ n) (answer : Option (Fin n))
    (hr : r.stop.result = some answer) (hg : Allowed p.allRequirements env)
    (hb : σ.observations + n ≤ r.remaining) :
    finishRead t p env i r = .ok (answer.map (fun x => (evaluateRead t i x).value)) := by
  cases hs : r.stop with
  | done x =>
    have ha : answer = some x := by simpa [hs, Stop.result] using hr.symm
    have hi := i.isLt
    have hx := x.isLt
    have budget : i.val + x.val + 2 ≤ r.remaining := by omega
    have gate := (checkRequirements_iff _ _).mpr (p.observation_allowed env hg i)
    simp [finishRead, hs, ha, observe, gate, Nat.not_lt.mpr budget, Except.map]
  | undefined a x =>
    have ha : answer = none := by simpa [hs, Stop.result] using hr.symm
    simp [finishRead, hs, ha]
  | budget a x needed => simp [hs, Stop.result] at hr
  | capability a x issue => simp [hs, Stop.result] at hr

/-- Each query restarts from x. No single finite budget for every word/formula
is claimed. k+n reserves the possible final read's table-head visits. -/
theorem B2_T5_readWord {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command)
    (x : Fin n) (i : σ.Observation) (b : Nat) (hg : Allowed p.allRequirements env)
    (hb : w.length * (σ.commands + n) + (σ.observations + n) ≤ b) :
    readWord engine t p env w x i b =
      .ok ((B2.run (system engine t) w x).map (fun y => (system engine t).read i y)) := by
  have he := B2_T4_execution engine t p env w x b
  have hc := he.conservation
  have hw := he.work_bound
  have enough : w.length * (σ.commands + n) ≤ b := by omega
  have hr := B2_T5_budgeted engine t p env w x b hg enough
  have left : σ.observations + n ≤ (execute engine t p env w x b).remaining := by omega
  exact finishRead_correct t p env i _ _ hr hg left

/-- The generic semantic query is a map of the final successful state. -/
theorem Hom_readWord {σ : Signature} {X : Type} {n : Nat}
    {engine : Engine} {t : Table σ n} {S : System σ X}
    (f : Adequacy.Hom (system engine t) S) (w : List σ.Command)
    (c : Fin n) (i : σ.Observation) :
    (B2.run (system engine t) w c).map (fun y => (system engine t).read i y) =
      (B2.run S w (f.map c)).map (S.read i) := by
  have hw := congrArg (fun u : Option X => u.map (S.read i)) (f.word w c)
  cases hs : B2.run (system engine t) w c with
  | none => simpa [hs] using hw
  | some y => simpa [hs, f.read] using hw

end B2.Runtime
