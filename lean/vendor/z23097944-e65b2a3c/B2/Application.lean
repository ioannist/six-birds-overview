import B2.RuntimeReadback
import B2.RealizationReadback

/-! The target bridge is independent data. Successful submitted observations
imply semantic application; existence of a different successful word does not.
No global adequacy or target equation is an assumed interpreter field. -/
namespace B2.Application
open Runtime Stored

deriving instance DecidableEq for Except

/-- Recover an actual evaluator result from a successful admitted read. -/
theorem observe_sound {σ : Signature} {n : Nat} (t : Table σ n) (p : Policy σ)
    (env : Environment) (i : σ.Observation) (x : Fin n) (b : Nat)
    (v : Probe (σ.Value i)) (h : observe t p env i x b = .ok v) :
    v = evaluateRead t i x := by
  unfold observe at h
  split at h
  · dsimp only at h
    split at h <;> contradiction
  · dsimp only at h
    split at h
    · contradiction
    · exact (Except.ok.inj h).symm

/-- No sufficient-budget hypothesis is needed for soundness of an actually
successful query. Refusal and semantic undefinedness cannot enter this branch. -/
theorem readWord_sound {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (w : List σ.Command) (x : Fin n)
    (i : σ.Observation) (b : Nat) (v : σ.Value i)
    (h : readWord engine t p env w x i b = .ok (some v)) :
    ∃ y, B2.run (system engine t) w x = some y ∧ (system engine t).read i y = v := by
  let r := execute engine t p env w x b
  have he : Executes engine t p env w x b r := B2_T4_execution _ _ _ _ _ _ _
  change finishRead t p env i r = .ok (some v) at h
  cases hs : r.stop with
  | done y =>
    have sr := he.semantic_sound (by simp [Stop.semantic,hs])
    have runeq : B2.run (system engine t) w x = some y := by
      simpa [Stop.result, hs] using sr.symm
    refine ⟨y,runeq,?_⟩
    cases ho : observe t p env i y r.remaining with
    | error reason => simp [finishRead, hs, ho, Except.map] at h
    | ok probe =>
      have eq : probe.value = v := by simpa [finishRead, hs, ho, Except.map] using h
      rw [observe_sound t p env i y r.remaining probe ho] at eq
      exact eq
  | undefined a y => simp [finishRead,hs] at h
  | budget a y need => simp [finishRead,hs] at h
  | capability a y reason => simp [finishRead,hs] at h

structure ReadBridge (σ : Signature) (n : Nat) where
  inputs : Nat
  scope : List (Fin inputs)
  state : Fin inputs → Fin n
  request : Fin inputs → List σ.Command
  observation : Fin inputs → σ.Observation
  target : (i : Fin inputs) → σ.Value (observation i)
  budget : Fin inputs → Nat

def Semantic {σ : Signature} {n : Nat} (R : System σ (Fin n)) (B : ReadBridge σ n) : Prop :=
  (∃ i, i ∈ B.scope) ∧ ∀ i, i ∈ B.scope → ∃ y,
    B2.run R (B.request i) (B.state i) = some y ∧ R.read (B.observation i) y = B.target i

def Actual {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) : Prop :=
  (∃ i, i ∈ B.scope) ∧ ∀ i, i ∈ B.scope →
    readWord engine t p env (B.request i) (B.state i) (B.observation i) (B.budget i) =
      .ok (some (B.target i))

instance actualDecidable {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) :
    Decidable (Actual engine t p env B) := by
  unfold Actual
  infer_instance

theorem actual_sound {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n)
    (h : Actual engine t p env B) : Semantic (system engine t) B := by
  refine ⟨h.1,?_⟩
  intro i hi
  exact readWord_sound engine t p env _ _ _ _ _ (h.2 i hi)

/-- Sufficient budgets give completeness for this FINITE query scope. The bound
reserves the final read. This does not identify resource refusal with falsehood. -/
theorem B2_T6_application_iff {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n)
    (hg : Allowed p.allRequirements env)
    (hb : ∀ i, i ∈ B.scope → (B.request i).length * (σ.commands+n) +
      (σ.observations+n) ≤ B.budget i) :
    Actual engine t p env B ↔ Semantic (system engine t) B := by
  constructor
  · exact actual_sound engine t p env B
  · rintro ⟨hne,hs⟩
    refine ⟨hne,?_⟩
    intro i hi
    obtain ⟨y,hy,ht⟩ := hs i hi
    rw [B2_T5_readWord engine t p env _ _ _ _ hg (hb i hi),hy]
    simp [ht]

/-- Submitted answers are separate from the target. The checker compares them
to actual query evaluation before using their successful values. -/
structure Packet {σ : Signature} {n : Nat} (B : ReadBridge σ n) where
  answers : (i : Fin B.inputs) → Except AdmissionIssue (Option (σ.Value (B.observation i)))

def Bound {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) (q : Packet B) : Prop :=
  ∀ i, i ∈ B.scope → q.answers i =
    readWord engine t p env (B.request i) (B.state i) (B.observation i) (B.budget i)

def AnswersTarget {σ : Signature} {n : Nat} (B : ReadBridge σ n) (q : Packet B) : Prop :=
  (∃ i, i ∈ B.scope) ∧ ∀ i, i ∈ B.scope → q.answers i = .ok (some (B.target i))

def produce {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) : Packet B :=
  ⟨fun i => readWord engine t p env (B.request i) (B.state i) (B.observation i) (B.budget i)⟩

theorem produce_bound {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) :
    Bound engine t p env B (produce engine t p env B) := fun _ _ => rfl

theorem packet_application {σ : Signature} {n : Nat} (engine : Engine) (t : Table σ n)
    (p : Policy σ) (env : Environment) (B : ReadBridge σ n) (q : Packet B)
    (h : Bound engine t p env B q) :
    AnswersTarget B q ↔ Actual engine t p env B := by
  constructor
  · rintro ⟨hn,ht⟩
    exact ⟨hn,fun i hi => (h i hi).symm.trans (ht i hi)⟩
  · rintro ⟨hn,ht⟩
    exact ⟨hn,fun i hi => (h i hi).trans (ht i hi)⟩

end B2.Application
