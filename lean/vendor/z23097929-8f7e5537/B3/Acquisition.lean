import B3.PortFamily
import B3.GrowingHost
import B3.OnlineAdequacy

/-! B3-T3: source-backed installation and actual fixed-host correspondence.
Proof maps occur ONLY in this bridge, not in the GrowingHost evaluator. -/
namespace B3.Acquisition
open Access Growing

abbrev Source := (n : Nat) × Ports.Vec n

def encode : {n : Nat} → Ports.Vec n → Buffer
  | 0, .nil => []
  | _+1, .snoc x b => b :: encode x

def decode : (xs : Buffer) → Ports.Vec xs.length
  | [] => .nil
  | b::xs => .snoc (decode xs) b

theorem encode_length (x : Ports.Vec n) : (encode x).length = n := by
  induction x with
  | nil => rfl
  | snoc x b ih => simp [encode, ih]

theorem encode_decode (xs : Buffer) : encode (decode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [decode, encode, ih]

theorem encoded_read (x : Ports.Vec n) (i : Fin n) :
    lookup (encode x) (n-1-i.val) = some (Ports.read x i) := by
  induction x with
  | nil => exact Fin.elim0 i
  | @snoc n x b ih =>
    by_cases h : i.val < n
    · have hj : n+1-1-i.val = (n-1-i.val)+1 := by omega
      simp only [encode, hj, lookup, Ports.read, h, dif_pos]
      exact ih ⟨i.val,h⟩
    · have hi : i.val = n := by have := i.isLt; omega
      simp [encode, lookup, Ports.read, h, hi]

theorem encoded_flip (x : Ports.Vec n) (i : Fin n) :
    update (encode x) (n-1-i.val) = some (encode (Ports.flip x i)) := by
  induction x with
  | nil => exact Fin.elim0 i
  | @snoc n x b ih =>
    by_cases h : i.val < n
    · have hj : n+1-1-i.val = (n-1-i.val)+1 := by omega
      simp only [encode, hj, update, Ports.flip, h, dif_pos]
      simp [ih ⟨i.val,h⟩, encode]
    · have hi : i.val = n := by have := i.isLt; omega
      simp [encode, update, Ports.flip, h, hi]

def enc (s : Source) : Buffer := encode s.2

def sourceProgram (s : Source) (e : Event) : Program (Outcome Source Output) :=
  match e with
  | .install stage key =>
    if stage = s.1 then .ask key
      (.pure (.ok ⟨s.1+1,.snoc s.2 false⟩ (.installed s.1)))
      (.pure (.ok ⟨s.1+1,.snoc s.2 true⟩ (.installed s.1)))
    else .pure (.stop .outsideSignature)
  | .read stage i =>
    if hs : stage = s.1 then
      if hi : i < s.1 then .pure (.ok s (.bit (Ports.read s.2 ⟨i,hi⟩)))
      else .pure (.stop .outsideSignature)
    else .pure (.stop .outsideSignature)
  | .flip stage i =>
    if hs : stage = s.1 then
      if hi : i < s.1 then .pure (.ok ⟨s.1,Ports.flip s.2 ⟨i,hi⟩⟩ .ack)
      else .pure (.stop .outsideSignature)
    else .pure (.stop .outsideSignature)

def outcomeMap (f : S → C) : Outcome S O → Outcome C O
  | .stop reason => .stop reason
  | .ok s out => .ok (f s) out

def programMap (f : S → C) : Program S → Program C
  | .pure a => .pure (f a)
  | .ask k no yes => .ask k (programMap f no) (programMap f yes)

def exceptMap (f : S → C) : Except Fault S → Except Fault C
  | .error reason => .error reason
  | .ok a => .ok (f a)

def resultMap (f : S → C) (r : Result S) : Result C :=
  ⟨exceptMap f r.value, r.used, r.trace⟩

theorem eval_map (env : Environment) (w : World) (t : Nat) (u : Used)
    (p : Program S) (f : S → C) :
    eval env w t (programMap f p) u = resultMap f (eval env w t p u) := by
  induction p generalizing u with
  | pure a => rfl
  | ask k no yes ihn ihy =>
    cases hg : gateway env w t u k with
    | error reason => simp [programMap, eval, hg, resultMap, exceptMap]
    | ok b => cases b <;> simp [programMap, eval, hg, ihn, ihy,
        resultMap, Result.prepend]

/-- Actual equation for the code that scans/reads/rebuilds the stored buffer. -/
theorem B3_T3_program (s : Source) (e : Event) :
    Growing.program (enc s) e = programMap (outcomeMap enc) (sourceProgram s e) := by
  rcases s with ⟨n,x⟩
  cases e with
  | install stage k =>
    by_cases h : stage = n <;>
      simp [Growing.program, sourceProgram, enc, scan_eq, encode_length,
        h, programMap, outcomeMap, encode]
  | read stage i =>
    by_cases hs : stage = n <;> by_cases hi : i < n
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        encoded_read x ⟨i,hi⟩, programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]
  | flip stage i =>
    by_cases hs : stage = n <;> by_cases hi : i < n
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        encoded_flip x ⟨i,hi⟩, programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]
    · simp [Growing.program, sourceProgram, enc, scan_eq, encode_length, hs, hi,
        programMap, outcomeMap]

def sourceMachine (env : Environment) (w : World) := gatedStep env w sourceProgram
def hostMachine (env : Environment) (w : World) := gatedStep env w Growing.program

def Rel (s : Source × Used × Nat) (c : Buffer × Used × Nat) : Prop :=
  enc s.1 = c.1 ∧ s.2.1 = c.2.1 ∧ s.2.2 = c.2.2

theorem «local» (env : Environment) (w : World) :
    LocalSimulation (sourceMachine env w) (hostMachine env w) Rel := by
  intro e s c h
  rcases s with ⟨s,u,t⟩
  rcases c with ⟨c,v,z⟩
  obtain ⟨hc,hu,ht⟩ := h
  simp only [Prod.fst, Prod.snd] at hc hu ht
  subst c; subst v; subst z
  have hm := eval_map env w t u (sourceProgram s e) (outcomeMap enc)
  rw [← B3_T3_program s e] at hm
  simp only [sourceMachine, hostMachine, gatedStep]
  rw [hm]
  cases hv : (eval env w t (sourceProgram s e) u).value with
  | error reason => simp [resultMap, exceptMap, hv, StepRel]
  | ok o => cases o <;> simp [resultMap, exceptMap, outcomeMap, hv, StepRel, Rel]

theorem B3_T3_words (env : Environment) (w : World) (s : Source) (u : Used)
    (t : Nat) (events : List Event) :
    RunRel Rel (run (sourceMachine env w) (s,u,t) events)
      (run (hostMachine env w) (enc s,u,t) events) :=
  mixed_word _ _ Rel («local» env w) _ _ ⟨rfl,rfl,rfl⟩ events

theorem B3_T3_language (env : Environment) (w : World) (s : Source) (u : Used)
    (t : Nat) (p : Formula Event Output) :
    Sat (sourceMachine env w) (s,u,t) p ↔
      Sat (hostMachine env w) (enc s,u,t) p :=
  faithful_language (simulation_faithful _ _ Rel («local» env w) _ _ ⟨rfl,rfl,rfl⟩) p

/-- One fixed source program and one fixed host program, independent of n and
of the unreleased source values. Unit artifact is no claim that code costs zero. -/
def hostCode : Online.Code Unit Unit Buffer Event Output where
  setup := fun _ => .pure ((),[])
  next := fun _ xs e => Growing.program xs e

def specCode : Online.Code Unit Unit Source Event Output where
  setup := fun _ => .pure ((),⟨0,.nil⟩)
  next := fun _ s e => sourceProgram s e

def sessionMap (s : Online.Session Unit Source Output) : Online.Session Unit Buffer Output :=
  ⟨s.artifact,enc s.state,s.used,s.outputs,s.queries,s.stop,s.processed⟩

theorem advance_map (env : Environment) (w : World) (t : Nat) (e : Event)
    (s : Online.Session Unit Source Output) :
    Online.advance env w t hostCode e (sessionMap s) =
      sessionMap (Online.advance env w t specCode e s) := by
  cases hf : s.stop with
  | some f => simp [Online.advance,sessionMap,hf]
  | none =>
    have hm := eval_map env w t s.used (sourceProgram s.state e) (outcomeMap enc)
    rw [← B3_T3_program s.state e] at hm
    simp only [Online.advance,sessionMap,hostCode,specCode,hf]
    rw [hm]
    cases hv : (eval env w t (sourceProgram s.state e) s.used).value with
    | error f => simp [resultMap,exceptMap,hv,sessionMap]
    | ok o => cases o <;> simp [resultMap,exceptMap,outcomeMap,hv,sessionMap]

theorem B3_T3_actual (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Source Output) (events : List Event) :
    Online.execute env w hostCode t (sessionMap s) events =
      sessionMap (Online.execute env w specCode t s events) := by
  induction events generalizing t s with
  | nil => rfl
  | cons e es ih =>
    simp only [Online.execute,advance_map]
    exact ih (t+1) (Online.advance env w t specCode e s)

theorem B3_T3_causal (env : Environment) (a b : World) (t n : Nat)
    (u v : List Event) (hp : u.take n = v.take n)
    (h : ReleasedEq env a b (t+n)) :
    Online.launch env a t hostCode () (u.take n) =
      Online.launch env b t hostCode () (v.take n) :=
  Online.B3_T1_initialized_prefix hostCode () u v n t hp h

/-- Horizon restriction is an actual prefix of the same execution; no stage-
specialized code or future answer table is chosen. -/
def through (env : Environment) (w : World) (t N : Nat) (events : List Event) :=
  Online.execute env w hostCode t (Online.start () [] [] []) (events.take N)

theorem B3_T3_restrict (env : Environment) (w : World) (t N M : Nat)
    (events : List Event) (h : N ≤ M) :
    through env w t N (events.take M) = through env w t N events := by
  simp [through, List.take_take, Nat.min_eq_left h]

end B3.Acquisition
