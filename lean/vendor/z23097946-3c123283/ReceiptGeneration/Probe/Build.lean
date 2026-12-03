import ReceiptGeneration.Probe.Eval
import ReceiptGeneration.Receipts.Core

namespace ReceiptGeneration.Probe

/-- Actual finite build trees. Guards are explicit constructor premises. -/
inductive Build (E : Environment) : {s : ProbeSort} → Code s → Type where
  | lit (b : Bool) : Build E (.lit b)
  | «public» : Build E .«public»
  | sensorY (allowed : E.ySource.isSome = true) : Build E .sensorY
  | publicCopy (allowed : E.copySource.isSome = true) : Build E .publicCopy
  | neg {p} : Build E p → Build E (.neg p)
  | conj {p q} : Build E p → Build E q → Build E (.conj p q)
  | pair {p q} : Build E p → Build E q → Build E (.pair p q)
  | fst {p} : Build E p → Build E (.fst p)
  | snd {p} : Build E p → Build E (.snd p)

namespace Build

theorem allowed {E : Environment} {s : ProbeSort} {p : Code s} (d : Build E p) :
    admitted E p = true := by
  induction d <;> simp_all [admitted]

def ofAllowed (E : Environment) : {s : ProbeSort} → (p : Code s) →
    admitted E p = true → Build E p
  | _, .lit b, _ => .lit b
  | _, .«public», _ => .«public»
  | _, .sensorY, h => .sensorY h
  | _, .publicCopy, h => .publicCopy h
  | _, .neg p, h => .neg (ofAllowed E p h)
  | _, .conj p q, h => .conj (ofAllowed E p (Bool.and_eq_true_iff.mp h).1)
      (ofAllowed E q (Bool.and_eq_true_iff.mp h).2)
  | _, .pair p q, h => .pair (ofAllowed E p (Bool.and_eq_true_iff.mp h).1)
      (ofAllowed E q (Bool.and_eq_true_iff.mp h).2)
  | _, .fst p, h => .fst (ofAllowed E p h)
  | _, .snd p, h => .snd (ofAllowed E p h)

end Build

theorem build_iff_allowed (E : Environment) {s : ProbeSort} (p : Code s) :
    Nonempty (Build E p) ↔ admitted E p = true :=
  ⟨fun ⟨d⟩ => d.allowed,fun h => ⟨Build.ofAllowed E p h⟩⟩

theorem build_total {E : Environment} {s : ProbeSort} {p : Code s} (d : Build E p) :
    ∀ z, ∃ r, eval E p z = some r ∧ r.value = denote p z := by
  intro z
  exact ⟨execute E p z,(RG_T5_eval E p z d.allowed).1,execute_value E p z⟩

structure FormationEvent where
  address : List Nat
  op : Op
  source : SourceRef
  literal : Option Bool
  premises : List (List Nat)
  deriving DecidableEq

def literal : {s : ProbeSort} → Code s → Option Bool
  | _, .lit b => some b
  | _, _ => none

def buildEvent (E : Environment) {s : ProbeSort} (p : Code s)
    (address : List Nat) (premises : List (List Nat)) : FormationEvent :=
  ⟨address,rootOp p,sourceOf E (rootOp p),literal p,premises⟩

def buildHistory (E : Environment) : {s : ProbeSort} → Code s → List Nat → List FormationEvent
  | _, .lit b, a => [buildEvent E (.lit b) a []]
  | _, .«public», a => [buildEvent E .«public» a []]
  | _, .sensorY, a => [buildEvent E .sensorY a []]
  | _, .publicCopy, a => [buildEvent E .publicCopy a []]
  | _, .neg p, a => buildHistory E p (a++[0]) ++ [buildEvent E (.neg p) a [a++[0]]]
  | _, .conj p q, a => buildHistory E p (a++[0]) ++ buildHistory E q (a++[1]) ++
      [buildEvent E (.conj p q) a [a++[0],a++[1]]]
  | _, .pair p q, a => buildHistory E p (a++[0]) ++ buildHistory E q (a++[1]) ++
      [buildEvent E (.pair p q) a [a++[0],a++[1]]]
  | _, .fst p, a => buildHistory E p (a++[0]) ++ [buildEvent E (.fst p) a [a++[0]]]
  | _, .snd p, a => buildHistory E p (a++[0]) ++ [buildEvent E (.snd p) a [a++[0]]]

/-- Indexed by the actual environment, code and inherited history. -/
structure BuildReceipt (E : Environment) {s : ProbeSort} (p : Code s)
    (inherited : List FormationEvent) where
  derivation : Build E p
  history : List FormationEvent
  bound : history = inherited ++ buildHistory E p []

def liftBuild {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) (H : List FormationEvent) : BuildReceipt E p H :=
  ⟨d,H++buildHistory E p [],rfl⟩

theorem liftBuild_erasure {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) (H : List FormationEvent) : (liftBuild d H).derivation = d := rfl

theorem liftBuild_prefix {E : Environment} {s : ProbeSort} {p : Code s}
    {H : List FormationEvent} (r : BuildReceipt E p H) :
    ∃ tail, r.history = H ++ tail := ⟨buildHistory E p [],r.bound⟩

/-- Buildability and successful total execution coincide for this finite syntax. -/
theorem RG_T5_build (E : Environment) {s : ProbeSort} (p : Code s) :
    Nonempty (Build E p) ↔ ∀ z, ∃ r, eval E p z = some r := by
  constructor
  · rintro ⟨d⟩ z
    exact (eval_success_iff E p z).mpr d.allowed
  · intro h
    exact (build_iff_allowed E p).mpr
      ((eval_success_iff E p ⟨false,false,false⟩).mp (h _))

end ReceiptGeneration.Probe
