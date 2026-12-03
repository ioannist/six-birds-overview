import B4.StationarySummary

namespace B4.Laboratory

def target (u v : Bool) : Bool := u != v

def fixture (u v : Bool) : World := fun k => match resolve k with
  | some .sensor1 | some .sensor2 => some (target u v)
  | some .premise => some v
  | none => none

def environment (once : Bool := false) : Environment :=
  ⟨fun _ => some { permitted:=true,installed:=true,release:=0,once:=once }⟩

def context (once : Bool := false) : Context := ⟨environment once,Kind.bytes,false⟩
def initial (u : Bool) : Session := {live:={«public»:=u}}
def route (k : Kind) : List Request :=
  [⟨.base,.install k,false⟩,⟨k.mode,.decide,false⟩]
def cycle (k : Kind) : List Request := route k ++ [⟨.goal,.rollback,false⟩]

/-- Literal finite-world calibration is an assumption about supplied providers,
not an authentication theorem. The constructor discharges it in this laboratory. -/
def Calibrated (u v : Bool) (w : World) : Prop :=
  w Slot.sensor1.key = some (target u v) ∧ w Slot.sensor2.key = some (target u v) ∧
  w Slot.premise.key = some v

theorem fixture_calibrated (u v : Bool) : Calibrated u v (fixture u v) := by
  simp [Calibrated,fixture]

theorem all_released (o : Bool) : AllReleased (environment o) := by
  intro s d h; cases Option.some.inj h; rfl

theorem code_calibrated (u v : Bool) (w : World) (h : Calibrated u v w)
    (t : Nat) (used : Mask) (k : Kind) :
    (eval (environment false) w t u used k.code).outcome = .ok (target u v) := by
  rcases h with ⟨h1,h2,h3⟩
  change w {source:=0, version:=1} = some (target u v) at h1
  change w {source:=0, version:=2} = some (target u v) at h2
  change w {source:=1, version:=1} = some v at h3
  cases k <;> simp [Kind.code, eval, query, gate, environment, Slot.key, resolve,
    h1, h2, h3, target, mark, Except.map]

/-- The read route and premise-computing route are actual interpreted executions. -/
theorem B4_T1_routes (u v : Bool) (k : Kind) :
    (run (context false) (fixture u v) (initial u) (route k)).live.decision = some (target u v) ∧
    (run (context false) (fixture u v) (initial u) (route k)).fault = none := by
  cases u <;> cases v <;> cases k <;> decide

/-- Measured private-source calls, not an uncharged target argument. -/
theorem route_one_query (u v : Bool) (k : Kind) :
    (run (context false) (fixture u v) (initial u) (route k)).gross.reads = 1 := by
  cases u <;> cases v <;> cases k <;> decide

theorem sensor_work (u v : Bool) :
    (run (context false) (fixture u v) (initial u) (route .sensor1)).gross = ⟨2,0,17,1⟩ ∧
    (run (context false) (fixture u v) (initial u) (route .sensor2)).gross = ⟨2,0,17,1⟩ := by
  cases u <;> cases v <;> decide

theorem inference_work (u v : Bool) :
    (run (context false) (fixture u v) (initial u) (route .inference)).gross = ⟨0,2,23,1⟩ := by
  cases u <;> cases v <;> decide

theorem reusable_rollback (u v : Bool) (k : Kind) :
    (run (context false) (fixture u v) (initial u) (cycle k)).live = (initial u).live ∧
    (run (context false) (fixture u v) (initial u) (cycle k)).history.length = 3 := by
  cases u <;> cases v <;> cases k <;> decide

theorem oneshot_rollback (u v : Bool) (k : Kind) :
    (run (context true) (fixture u v) (initial u) (cycle k)).live.mode = .base ∧
    (run (context true) (fixture u v) (initial u) (cycle k)).live.consumed.get k.slot = true := by
  cases u <;> cases v <;> cases k <;> decide

theorem oneshot_requery_refused (u v : Bool) (k : Kind) :
    (run (context true) (fixture u v) (initial u) (cycle k ++ route k)).fault = some .consumed := by
  cases u <;> cases v <;> cases k <;> decide

def NoSource : Expr → Prop
  | .lit _ | .«public» => True
  | .ask _ => False
  | .neg p => NoSource p
  | .xor p q => NoSource p ∧ NoSource q

theorem base_world_independent (e : Environment) (w w' : World) (t : Nat)
    (u : Bool) (used : Mask) (p : Expr) (h : NoSource p) :
    eval e w t u used p = eval e w' t u used p := by
  induction p generalizing used with
  | lit b => rfl
  | «public» => rfl
  | ask k => exact False.elim h
  | neg p ih => simp [eval,ih used h]
  | xor p q ihp ihq => simp [eval,ihp used h.1,ihq _ h.2]

/-- P1/P14 factorization/grammar blindness instance. -/
theorem no_base_target : ¬ ∃ f : Bool → Bool, ∀ u v, f u = target u v := by
  rintro ⟨f,h⟩
  have a := h false false
  have b := h false true
  simp [target] at a b
  rw [a] at b
  cases b

/-- Correct target whenever a goal is reached, for arbitrary finite words. -/
def Correct (u v : Bool) (s : Live) : Prop :=
  s.«public» = u ∧ (s.mode = .goal → s.decision = some (target u v))

theorem body_correct (u v : Bool) (s : Live) (verb : Verb) (t : Nat)
    (h : Correct u v s) : Correct u v (body (context false) (fixture u v) t s verb).live := by
  rcases h with ⟨hu,hg⟩
  cases verb with
  | install k =>
    cases k <;> simp [body,context,load_exact,decode_bytes,succeed,Live.install,Correct,Kind.mode,hu]
  | rollback => simp [body,succeed,Live.rollback,Correct,hu]
  | decide =>
    cases hk : modeKind s.mode with
    | none => simpa [body,hk,fail,Correct] using And.intro hu hg
    | some k =>
      simp only [body,hk,load_exact]
      split
      · simpa [fail,Correct] using And.intro hu hg
      · rename_i hn
        have hd : decode s.blob = some k := by simpa using Classical.byContradiction hn
        have he := code_calibrated u v (fixture u v) (fixture_calibrated u v) t s.consumed k
        have he' : (eval (environment false) (fixture u v) t s.«public» s.consumed k.code).outcome = .ok (target u v) := by
          simpa [hu] using he
        simp [hd, he, context, succeed, Live.finish, Correct, hu]

theorem attempt_correct (u v : Bool) (s : Live) (r : Request) (t : Nat)
    (h : Correct u v s) : Correct u v (attempt (context false) (fixture u v) t s r).live := by
  cases hp : preflight (context false) s r with
  | some f => simpa [attempt,hp,fail] using h
  | none => simpa [attempt,hp] using body_correct u v s r.verb t h

theorem B4_T1_target_preservation (u v : Bool) (rs : List Request) :
    Correct u v (run (context false) (fixture u v) (initial u) rs).live := by
  have gen : ∀ s : Session, Correct u v s.live →
      Correct u v (run (context false) (fixture u v) s rs).live := by
    induction rs with
    | nil => intro s h; exact h
    | cons r rs ih =>
      intro s h
      apply ih
      cases hs : s.fault with
      | some f => simpa [advance,hs] using h
      | none => simpa [advance,hs] using attempt_correct u v s.live r s.tick h
  apply gen
  simp [initial,Correct]

end B4.Laboratory
