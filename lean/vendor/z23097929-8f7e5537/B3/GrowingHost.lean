import B3.GrowingInterface

/-! Fixed newest-first buffer evaluator. No vector specification is imported.
All scans, reads and copied cells are counted by structural recurrences. -/
namespace B3.Growing
open Access

abbrev Buffer := List Bool

/-- Tail-recursive counting pass. Each cons cell visited adds one head visit. -/
def scanAux : Buffer → Nat → Nat
  | [], acc => acc
  | _::xs, acc => scanAux xs (acc+1)

def scan (xs : Buffer) := scanAux xs 0

theorem scanAux_eq (xs : Buffer) (a : Nat) : scanAux xs a = a + xs.length := by
  induction xs generalizing a with
  | nil => simp [scanAux]
  | cons x xs ih => simp [scanAux, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem scan_eq (xs : Buffer) : scan xs = xs.length := by simp [scan, scanAux_eq]

def lookup : Buffer → Nat → Option Bool
  | [], _ => none
  | b::_, 0 => some b
  | _::xs, j+1 => lookup xs j

/-- Recursive presentation of the descend/rebuild abstract machine. The Python
instance uses a stack then an iterative rebuilding loop, with the same cells. -/
def update : Buffer → Nat → Option Buffer
  | [], _ => none
  | b::xs, 0 => some ((!b)::xs)
  | b::xs, j+1 => (update xs j).map (b::·)

def visits : Buffer → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 1
  | _::xs, j+1 => 1 + visits xs j

def writes : Buffer → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 1
  | _::xs, j+1 => match update xs j with
      | none => 0
      | some _ => 1 + writes xs j

theorem lookup_exists (xs : Buffer) (j : Nat) (h : j < xs.length) :
    ∃ b, lookup xs j = some b := by
  induction xs generalizing j with
  | nil => simp at h
  | cons b xs ih =>
    cases j with
    | zero => exact ⟨b,rfl⟩
    | succ j => exact ih j (by simpa using h)

theorem update_exists_length (xs : Buffer) (j : Nat) (h : j < xs.length) :
    ∃ ys, update xs j = some ys ∧ ys.length = xs.length := by
  induction xs generalizing j with
  | nil => simp at h
  | cons b xs ih =>
    cases j with
    | zero => exact ⟨(!b)::xs,rfl,rfl⟩
    | succ j =>
      obtain ⟨ys,hy,hl⟩ := ih j (by simpa using h)
      exact ⟨b::ys,by simp [update,hy],by simp [hl]⟩

theorem visits_eq (xs : Buffer) (j : Nat) (h : j < xs.length) :
    visits xs j = j+1 := by
  induction xs generalizing j with
  | nil => simp at h
  | cons b xs ih =>
    cases j with
    | zero => rfl
    | succ j => simp [visits, ih j (by simpa using h), Nat.add_comm]

theorem writes_eq (xs : Buffer) (j : Nat) (h : j < xs.length) :
    writes xs j = j+1 := by
  induction xs generalizing j with
  | nil => simp at h
  | cons b xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj : j < xs.length := by simpa using h
      obtain ⟨ys,hy,_⟩ := update_exists_length xs j hj
      simp [writes, hy, ih j hj, Nat.add_comm]

/-- One event only. The branch buffers for install are built before asking;
there are two provisional cons cells, counted in HostCost, not a free single write. -/
def program (xs : Buffer) (event : Event) : Program (Outcome Buffer Output) :=
  let n := scan xs
  match event with
  | .install stage key =>
    if stage = n then .ask key
      (.pure (.ok (false::xs) (.installed n)))
      (.pure (.ok (true::xs) (.installed n)))
    else .pure (.stop .outsideSignature)
  | .read stage i =>
    if stage = n ∧ i < n then
      match lookup xs (n-1-i) with
      | none => .pure (.stop .invalidSetup)
      | some b => .pure (.ok xs (.bit b))
    else .pure (.stop .outsideSignature)
  | .flip stage i =>
    if stage = n ∧ i < n then
      match update xs (n-1-i) with
      | none => .pure (.stop .invalidSetup)
      | some ys => .pure (.ok ys .ack)
    else .pure (.stop .outsideSignature)


theorem wrong_stage_pure (xs : Buffer) (e : Event) (h : e.stage ≠ xs.length) :
    program xs e = .pure (.stop .outsideSignature) := by
  cases e <;> simp_all [Event.stage, program, scan_eq]

theorem at_most_one_query (xs : Buffer) (e : Event) :
    maxQueries (program xs e) ≤ 1 := by
  cases e with
  | install n k => by_cases h : n = scan xs <;> simp [program,h,maxQueries]
  | read n i =>
    by_cases h : n = scan xs ∧ i < scan xs
    · simp only [program,h,if_true]; cases lookup xs (scan xs-1-i) <;> simp [maxQueries]
    · simp [program,h,maxQueries]
  | flip n i =>
    by_cases h : n = scan xs ∧ i < scan xs
    · simp only [program,h,if_true]; cases update xs (scan xs-1-i) <;> simp [maxQueries]
    · simp [program,h,maxQueries]

end B3.Growing
