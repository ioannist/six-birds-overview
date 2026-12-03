import B2.Cost

/-! Actual code loading and initialized admission. This constructs a bound
runtime object; it deliberately does not certify an arbitrary engine adequate.
The empty case is representable but has no initial Fin 0 inhabitant. -/
namespace B2.Activation
open Stored Runtime

inductive Issue where
  | representation (reason : DecodeIssue)
  | admission (reason : AdmissionIssue)
  | missingInitial
  | invalidInitial (value states : Nat)
  deriving DecidableEq, Repr

structure Activated (σ : Signature) where
  bytes : List Nat
  data : Data σ
  decoded : decode σ bytes = .ok data
  engine : Engine
  policy : Policy σ
  environment : Environment
  allowed : Allowed policy.allRequirements environment
  stored : bytes.length ≤ environment.storageBytes
  initial : Fin data.states

/-- The optional Nat input does not assume inhabitation of the represented
carrier. Every successful result supplies the actual checked inhabitant. -/
def activate (σ : Signature) (bytes : List Nat) (engine : Engine)
    (policy : Policy σ) (env : Environment) (initial : Option Nat) : Except Issue (Activated σ) :=
  match hd : decode σ bytes with
  | .error reason => .error (.representation reason)
  | .ok d =>
    match hp : checkRequirements policy.allRequirements env with
    | .error reason => .error (.admission reason)
    | .ok u =>
      if hb : bytes.length > env.storageBytes then
        .error (.admission (.insufficientBudget bytes.length env.storageBytes))
      else if hz : d.states = 0 then .error (.admission .noInitialInhabitant)
      else match initial with
      | none => .error .missingInitial
      | some x =>
        if hx : x < d.states then
          .ok {
            bytes := bytes
            data := d
            decoded := hd
            engine := engine
            policy := policy
            environment := env
            allowed := (checkRequirements_iff _ _).mp (by cases u; exact hp)
            stored := by omega
            initial := ⟨x,hx⟩ }
        else .error (.invalidInitial x d.states)

/-- Under independently checked gates, this actual loader constructs a package
using exactly the submitted bytes, decoded table and initialized state. -/
theorem B2_T4_construct {σ : Signature} (bytes : List Nat) (d : Data σ)
    (engine : Engine) (policy : Policy σ) (env : Environment) (x : Fin d.states)
    (hd : decode σ bytes = .ok d) (hp : Allowed policy.allRequirements env)
    (hb : bytes.length ≤ env.storageBytes) :
    ∃ a, activate σ bytes engine policy env (some x.val) = .ok a ∧
      a.bytes = bytes ∧ a.data = d ∧ a.engine = engine ∧ a.initial.val = x.val := by
  have hg := (checkRequirements_iff _ _).mpr hp
  have hx := x.isLt
  have hz : d.states ≠ 0 := by omega
  unfold activate
  split
  · rename_i reason hdec
    rw [hdec] at hd
    contradiction
  · rename_i d' hdec
    have ed : d' = d := Except.ok.inj (hdec.symm.trans hd)
    subst d'
    split
    · rename_i reason hreq
      rw [hreq] at hg
      contradiction
    · rename_i u hreq
      cases u
      split
      · rename_i hlarge
        omega
      · rename_i hlarge
        split
        · rename_i hempty
          contradiction
        · rename_i y hsome
          cases hsome
          split
          · rename_i hx'
            exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
          · rename_i hx'
            exact False.elim (hx' hx)

/-- Successful objects carry the decoder equation and a valid initial state;
these are data-dependent facts, not successful labels. -/
theorem Activated.binding {σ : Signature} (a : Activated σ) :
    decode σ a.bytes = .ok a.data ∧ Invariant a.data.states a.initial.val ∧
    a.bytes.length ≤ a.environment.storageBytes ∧ Allowed a.policy.allRequirements a.environment :=
  ⟨a.decoded,a.initial.isLt,a.stored,a.allowed⟩

theorem no_empty_activation {σ : Signature} (a : Activated σ) (h : a.data.states = 0) : False := by
  have hx := a.initial.isLt
  omega

theorem activate_empty {σ : Signature} (bytes : List Nat) (d : Data σ)
    (engine : Engine) (policy : Policy σ) (env : Environment) (initial : Option Nat)
    (hd : decode σ bytes = .ok d) (hp : Allowed policy.allRequirements env)
    (hb : bytes.length ≤ env.storageBytes) (hz : d.states = 0) :
    activate σ bytes engine policy env initial = .error (.admission .noInitialInhabitant) := by
  have hg := (checkRequirements_iff _ _).mpr hp
  unfold activate
  split
  · rename_i reason hdec
    rw [hdec] at hd
    contradiction
  · rename_i d' hdec
    have ed : d' = d := Except.ok.inj (hdec.symm.trans hd)
    subst d'
    split
    · rename_i reason hreq
      rw [hreq] at hg
      contradiction
    · rename_i u hreq
      rw [dif_neg (Nat.not_lt.mpr hb), dif_pos hz]

/-- Every accepted tape is canonical, with no appended invisible payload. -/
theorem Activated.canonical_bytes {σ : Signature} (a : Activated σ) : encode a.data = a.bytes :=
  B2_T3_canonical a.decoded

def Activated.run {σ : Signature} (a : Activated σ) (word : List σ.Command) (budget : Nat) :
    Run σ a.data.states := execute a.engine a.data.table a.policy a.environment word a.initial budget

theorem Activated.run_verified {σ : Signature} (a : Activated σ)
    (word : List σ.Command) (budget : Nat) :
    Executes a.engine a.data.table a.policy a.environment word a.initial budget (a.run word budget) :=
  B2_T4_execution _ _ _ _ _ _ _

theorem Activated.sufficient_budget {σ : Signature} (a : Activated σ)
    (word : List σ.Command) (budget : Nat)
    (hb : word.length * (σ.commands + a.data.states) ≤ budget) : (a.run word budget).stop.semantic :=
  (a.run_verified word budget).sufficient_budget a.allowed hb

/-- Primitive readout success for this admitted environment and enough budget. -/
theorem Activated.observe {σ : Signature} (a : Activated σ) (i : σ.Observation)
    (x : Fin a.data.states) (budget : Nat) (hb : i.val + x.val + 2 ≤ budget) :
    observe a.data.table a.policy a.environment i x budget = .ok (evaluateRead a.data.table i x) := by
  have hg := (checkRequirements_iff _ _).mpr (a.policy.observation_allowed a.environment a.allowed i)
  simp [Runtime.observe, hg, Nat.not_lt.mpr hb]

end B2.Activation
