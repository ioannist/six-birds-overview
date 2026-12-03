import Std

/-! B3 phase 1. Deterministic external-boundary semantics. The weak comparison
is observational: no injective encoder or full-state decoder is assumed. -/
namespace B3
variable {S C E O : Type}

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error a, .error b =>
      match decEq a b with
      | .isTrue h => .isTrue (congrArg Except.error h)
      | .isFalse h => .isFalse (fun hab => h (Except.error.inj hab))
  | .ok a, .ok b =>
      match decEq a b with
      | .isTrue h => .isTrue (congrArg Except.ok h)
      | .isFalse h => .isFalse (fun hab => h (Except.ok.inj hab))
  | .error _, .ok _ => .isFalse (fun h => nomatch h)
  | .ok _, .error _ => .isFalse (fun h => nomatch h)

inductive Fault where
  | semanticUndefined | outsideSignature | permission | unknownSource
  | notInstalled | unreleased | replayed | missingAnswer | budget | invalidSetup
  deriving DecidableEq, Repr

inductive Outcome (C O : Type) where
  | ok (state : C) (output : O)
  | stop (reason : Fault)
  deriving Repr, DecidableEq

abbrev Machine (C E O : Type) := E → C → Outcome C O

structure Run (C O : Type) where
  state : C
  outputs : List O
  stop : Option Fault
  processed : Nat
  deriving Repr, DecidableEq

def run (step : Machine C E O) (state : C) : List E → Run C O
  | [] => ⟨state, [], none, 0⟩
  | e :: es => match step e state with
    | .stop f => ⟨state, [], some f, 1⟩
    | .ok next out =>
      let tail := run step next es
      ⟨tail.state, out :: tail.outputs, tail.stop, tail.processed + 1⟩

structure View (O : Type) where
  outputs : List O
  stop : Option Fault
  processed : Nat
  deriving Repr, DecidableEq

def Run.view (r : Run C O) : View O := ⟨r.outputs, r.stop, r.processed⟩

variable {spec : Machine S E O} {host : Machine C E O}
variable {s : S} {c : C} {R : S → C → Prop}
variable {scopeS : S → Prop} {scopeC : C → Prop}

def ObservableFaithful (spec : Machine S E O) (host : Machine C E O)
    (source : S) (initial : C) : Prop :=
  ∀ word, (run spec source word).view = (run host initial word).view

/-- Local agreement can relate many source states to one host state. -/
def StepRel (R : S → C → Prop) : Outcome S O → Outcome C O → Prop
  | .ok s o, .ok c v => R s c ∧ o = v
  | .stop f, .stop g => f = g
  | _, _ => False

instance [DecidableEq O] (R : S → C → Prop) [∀ s c, Decidable (R s c)]
    (a : Outcome S O) (b : Outcome C O) : Decidable (StepRel R a b) := by
  cases a <;> cases b <;> simp [StepRel] <;> infer_instance

def LocalSimulation (spec : Machine S E O) (host : Machine C E O)
    (R : S → C → Prop) : Prop :=
  ∀ e s c, R s c → StepRel R (spec e s) (host e c)

def RunRel (R : S → C → Prop) (a : Run S O) (b : Run C O) : Prop :=
  R a.state b.state ∧ a.outputs = b.outputs ∧ a.stop = b.stop ∧
    a.processed = b.processed

/-- B3-T1 local-to-global theorem, including failure tags and completed prefix. -/
theorem mixed_word (spec : Machine S E O) (host : Machine C E O)
    (R : S → C → Prop) (stepSim : LocalSimulation spec host R)
    (s : S) (c : C) (h : R s c) (word : List E) :
    RunRel R (run spec s word) (run host c word) := by
  induction word generalizing s c with
  | nil => exact ⟨h, rfl, rfl, rfl⟩
  | cons e es ih =>
    have hm := stepSim e s c h
    cases hs : spec e s with
    | stop f =>
      cases hc : host e c with
      | stop g =>
        have he : f = g := by simpa [StepRel, hs, hc] using hm
        subst g
        simpa [RunRel, run, hs, hc] using (show R s c ∧ ([] : List O) = [] ∧
          (some f : Option Fault) = some f ∧ (1 : Nat) = 1 from ⟨h,rfl,rfl,rfl⟩)
      | ok d v => simp [StepRel, hs, hc] at hm
    | ok t o =>
      cases hc : host e c with
      | stop g => simp [StepRel, hs, hc] at hm
      | ok d v =>
        have he : R t d ∧ o = v := by simpa [StepRel, hs, hc] using hm
        obtain ⟨hr, ho, hf, hn⟩ := ih t d he.1
        exact ⟨by simpa [run, hs, hc] using hr,
          by simp [run, hs, hc, he.2, ho],
          by simpa [run, hs, hc] using hf,
          by simpa [run, hs, hc] using hn⟩

theorem simulation_faithful (spec : Machine S E O) (host : Machine C E O)
    (R : S → C → Prop) (stepSim : LocalSimulation spec host R)
    (s : S) (c : C) (h : R s c) : ObservableFaithful spec host s c := by
  intro word
  obtain ⟨_, ho, hf, hn⟩ := mixed_word spec host R stepSim s c h word
  simp only [Run.view]
  rw [ho, hf, hn]

/-- A convenient sufficient witness, NOT the definition of all competitors.
The successor relation includes invariant closure, not only decoded values. -/
structure InvariantRefinement (spec : Machine S E O) (host : Machine C E O) where
  invariant : C → Prop
  decode : C → S
  «local» : ∀ e c, invariant c →
    StepRel (fun s d => invariant d ∧ decode d = s)
      (spec e (decode c)) (host e c)

theorem InvariantRefinement.simulation
    (f : InvariantRefinement spec host) :
    LocalSimulation spec host (fun s c => f.invariant c ∧ f.decode c = s) := by
  intro e s c h
  rw [← h.2]
  exact f.«local» e c h.1

theorem InvariantRefinement.faithful
    (f : InvariantRefinement spec host) (c : C) (h : f.invariant c) :
    ObservableFaithful spec host (f.decode c) c :=
  simulation_faithful spec host _ f.simulation _ _ ⟨h, rfl⟩

inductive Formula (E O : Type) where
  | finishes (word : List E)
  | transcript (word : List E) (outputs : List O)
  | stopped (word : List E) (reason : Fault)
  | neg (p : Formula E O)
  | conj (p q : Formula E O)

def Sat (M : Machine C E O) (c : C) : Formula E O → Prop
  | .finishes w => (run M c w).stop = none
  | .transcript w os => (run M c w).outputs = os
  | .stopped w f => (run M c w).stop = some f
  | .neg p => ¬ Sat M c p
  | .conj p q => Sat M c p ∧ Sat M c q

theorem faithful_language (h : ObservableFaithful spec host s c)
    (p : Formula E O) : Sat spec s p ↔ Sat host c p := by
  have ho : ∀ w, (run spec s w).outputs = (run host c w).outputs :=
    fun w => congrArg View.outputs (h w)
  have hf : ∀ w, (run spec s w).stop = (run host c w).stop :=
    fun w => congrArg View.stop (h w)
  induction p with
  | finishes w => simp only [Sat, hf w]
  | transcript w os => simp only [Sat, ho w]
  | stopped w f => simp only [Sat, hf w]
  | neg p ih => exact not_congr ih
  | conj p q ih iq => exact and_congr ih iq

/-- Equality on reached related states does not supply coverage of other states. -/
theorem scoped_language (stepSim : LocalSimulation spec host R)
    (coverS : ∀ s, scopeS s → ∃ c, scopeC c ∧ R s c)
    (coverC : ∀ c, scopeC c → ∃ s, scopeS s ∧ R s c)
    (p : Formula E O) :
    (∀ s, scopeS s → Sat spec s p) ↔ (∀ c, scopeC c → Sat host c p) := by
  constructor
  · intro h c hc
    obtain ⟨s, hs, hr⟩ := coverC c hc
    exact (faithful_language (simulation_faithful spec host R stepSim s c hr) p).mp (h s hs)
  · intro h s hs
    obtain ⟨c, hc, hr⟩ := coverS s hs
    exact (faithful_language (simulation_faithful spec host R stepSim s c hr) p).mpr (h c hc)

end B3
