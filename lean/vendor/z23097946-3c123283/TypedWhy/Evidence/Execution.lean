import TypedWhy.Evidence
import TypedWhy.FiniteSearch
namespace TypedWhy
universe u v w

/-- Raw finite run data, before checking the evaluator equation. -/
structure RunRow {I : Type u} {O : Type v} (E : ExecutionModel I O) where
  input : I
  output : O
  trace : E.Trace

instance {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
    {E : ExecutionModel I O} [DecidableEq E.Trace] : DecidableEq (RunRow E) :=
  fun a b =>
    match a, b with
    | ⟨ai, ao, atrace⟩, ⟨bi, bo, btrace⟩ =>
      if hi : ai = bi then
        if ho : ao = bo then
          if ht : atrace = btrace then
            isTrue (by subst bi; subst bo; subst btrace; rfl)
          else isFalse (fun h => ht (congrArg RunRow.trace h))
        else isFalse (fun h => ho (congrArg RunRow.output h))
      else isFalse (fun h => hi (congrArg RunRow.input h))

/-- The target equation is independent of the recorded output and trace. -/
def RunRowValid {I : Type u} {O : Type v} {E : ExecutionModel I O}
    (allowed : I → Bool) (target : I → Option O) (code : E.Code) (r : RunRow E) : Prop :=
  allowed r.input = true ∧ target r.input = some r.output ∧
  E.eval code r.input = some (r.output,r.trace)

def runRowValidDecidable {I : Type u} {O : Type v} [DecidableEq O]
    {E : ExecutionModel I O} [DecidableEq E.Trace]
    (allowed : I → Bool) (target : I → Option O) (code : E.Code) (r : RunRow E) :
    Decidable (RunRowValid allowed target code r) :=
  if ha : allowed r.input = true then
    if ht : target r.input = some r.output then
      if he : E.eval code r.input = some (r.output, r.trace) then
        isTrue ⟨ha, ht, he⟩
      else isFalse (fun h => he h.2.2)
    else isFalse (fun h => ht h.2.1)
  else isFalse (fun h => ha h.1)

def checkRunRow {I : Type u} {O : Type v} [DecidableEq O]
    {E : ExecutionModel I O} [DecidableEq E.Trace]
    (allowed : I → Bool) (target : I → Option O) (code : E.Code) (r : RunRow E) :
    Option (PLift (RunRowValid allowed target code r)) := by
  letI := runRowValidDecidable allowed target code r
  exact if h : RunRowValid allowed target code r then some ⟨h⟩ else none

/-- Covered execution evidence does not require a default trace off-domain. -/
structure ScopedProgramEvidence {I : Type u} {O : Type v} (E : ExecutionModel I O)
    (allowed : I → Bool) (target : I → Option O) (code : E.Code) where
  rows : List (RunRow E)
  valid : ∀ r, r ∈ rows → RunRowValid allowed target code r
  coverage : ∀ x, allowed x = true → ∃ r, r ∈ rows ∧ r.input = x

/-- Whole-program agreement is independent of the checking procedure. -/
def ProgramRowsValid {I : Type u} {O : Type v} {E : ExecutionModel I O}
    (allowed : I → Bool) (target : I → Option O) (code : E.Code)
    (rows : List (RunRow E)) : Prop :=
  (∀ r, r ∈ rows → RunRowValid allowed target code r) ∧
  (∀ x, allowed x = true → ∃ r, r ∈ rows ∧ r.input = x)

/-- Finite row equations followed by an independently complete input scan. -/
def checkProgramRows {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
    {E : ExecutionModel I O} [DecidableEq E.Trace]
    (F : FiniteCarrier I) (allowed : I → Bool) (target : I → Option O)
    (code : E.Code) (rows : List (RunRow E)) :
    Option (ScopedProgramEvidence E allowed target code) := by
  letI : DecidablePred (RunRowValid allowed target code) :=
    fun r => runRowValidDecidable allowed target code r
  match searchList (fun r => ¬ RunRowValid allowed target code r) rows with
  | .found _ _ _ => exact none
  | .absent good =>
    match searchFinite F (fun x => allowed x = true ∧ ¬ ∃ r, r ∈ rows ∧ r.input = x) with
    | .found _ _ => exact none
    | .absent cover =>
      exact some ⟨rows,(fun r hr => by
        by_cases h : RunRowValid allowed target code r
        · exact h
        · exact False.elim (good r hr h)),(fun x hx => by
          by_cases h : ∃ r, r ∈ rows ∧ r.input = x
          · exact h
          · exact False.elim (cover x ⟨hx,h⟩))⟩

theorem scopedProgram_sound {I : Type u} {O : Type v} {E : ExecutionModel I O}
    {allowed : I → Bool} {target : I → Option O} {code : E.Code}
    (p : ScopedProgramEvidence E allowed target code) (x : I) (hx : allowed x = true) :
    ∃ y tr, target x = some y ∧ E.eval code x = some (y,tr) := by
  obtain ⟨r,hr,he⟩ := p.coverage x hx
  have h := p.valid r hr
  subst x
  exact ⟨r.output,r.trace,h.2.1,h.2.2⟩

theorem checkProgramRows_complete {I : Type u} {O : Type v}
    [DecidableEq I] [DecidableEq O] {E : ExecutionModel I O} [DecidableEq E.Trace]
    (F : FiniteCarrier I) (allowed : I → Bool) (target : I → Option O)
    (code : E.Code) (rows : List (RunRow E)) (h : ProgramRowsValid allowed target code rows) :
    ∃ p, checkProgramRows F allowed target code rows = some p ∧ p.rows = rows := by
  letI : DecidablePred (RunRowValid allowed target code) :=
    fun r => runRowValidDecidable allowed target code r
  cases hs : searchList (fun r => ¬ RunRowValid allowed target code r) rows with
  | found r hr bad =>
    exact False.elim (bad (h.1 r hr))
  | absent good =>
    cases hc : searchFinite F
        (fun x => allowed x = true ∧ ¬ ∃ r, r ∈ rows ∧ r.input = x) with
    | found x hx =>
      exact False.elim (hx.2 (h.2 x hx.1))
    | absent cover =>
      refine ⟨⟨rows, h.1, h.2⟩, ?_, rfl⟩
      simp [checkProgramRows, hs, hc]

/-- An empty covered domain permits empty run evidence, not a substantive truth. -/
theorem empty_program_rows {I : Type u} {O : Type v} {E : ExecutionModel I O}
    (target : I → Option O) (code : E.Code) :
    ProgramRowsValid (fun _ => false) target code [] := by
  constructor
  · intro r hr; cases hr
  · intro x hx; cases hx

/-- This theorem uses the original Phase-0 evidence interface without
promoting a point to a program or a program to an all-true claim. -/
theorem TW_T4_evidence {I : Type u} {O : Type v} (E : ExecutionModel I O) :
    (∀ p x y, (e : PointEvidence E p x y) →
      E.eval p x = some (y,e.trace)) ∧
    (∀ p xs target, ProgramEvidence E p xs target →
      Coverage (fun _ : I => True) xs →
      ∀ x, ∃ tr, E.eval p x = some (target x,tr)) := by
  constructor
  · intro p x y e; exact e.evaluates
  · intro p xs target ev cov x
    exact ⟨ev.traces x, ev.agrees x (cov.covers x True.intro)⟩

end TypedWhy
