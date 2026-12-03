import C1.Receipt.Meaning

namespace C1.Receipt

inductive Status where
  | missing | supported | refuted
  deriving DecidableEq, Repr

def status : Option Bool → Status
  | none => .missing | some true => .supported | some false => .refuted

structure Normalized where
  grades : Slot → Status
  /-- No physical-occurrence/source-authentication assertion is constructed. -/
  externalAuthenticated : Bool := false

noncomputable def normalize (t : Task nf mf nb mb) (p : Packet nf nb) : Option Normalized := by
  classical
  exact if Bound t p then some ⟨fun s=>status (p.evidence s),false⟩ else none

noncomputable def Requested (t : Task nf mf nb mb) (p : Packet nf nb) (ss : List Slot) : Prop :=
  Bound t p ∧ ∀ s∈ss, p.evidence s=some true

theorem C1_T5_normalize_iff (t : Task nf mf nb mb) (p : Packet nf nb) :
    (normalize t p).isSome=true ↔ Bound t p := by
  classical
  by_cases h:Bound t p <;> simp [normalize,h]

theorem status_supported (a : Option Bool) : status a=.supported ↔ a=some true := by
  cases a with | none=>simp [status] | some b=>cases b <;> simp [status]

theorem status_refuted (a : Option Bool) : status a=.refuted ↔ a=some false := by
  cases a with | none=>simp [status] | some b=>cases b <;> simp [status]

theorem status_missing (a : Option Bool) : status a=.missing ↔ a=none := by
  cases a with | none=>simp [status] | some b=>cases b <;> simp [status]

theorem C1_T5_supported_meaning (t : Task nf mf nb mb) (p : Packet nf nb)
    (h:Bound t p) (s:Slot) (hs:status (p.evidence s)=.supported) :
    Available t p s ∧ Meaning t p s := by
  have he:= (status_supported _).mp hs
  have ht:=h.2.2.2.2.2.2 s true he
  exact ⟨ht.1,ht.2.mp rfl⟩

theorem C1_T5_refuted_meaning (t : Task nf mf nb mb) (p : Packet nf nb)
    (h:Bound t p) (s:Slot) (hs:status (p.evidence s)=.refuted) :
    Available t p s ∧ ¬Meaning t p s := by
  have ht:=h.2.2.2.2.2.2 s false ((status_refuted _).mp hs)
  exact ⟨ht.1,fun hm=>Bool.noConfusion (ht.2.mpr hm)⟩

/-- On the same bound packet, support is exactly supplied truthful evidence,
not mere truth of an obligation whose evidence has not been supplied. -/
theorem C1_T5_grade_correspondence (t : Task nf mf nb mb) (p : Packet nf nb)
    (h : Bound t p) (s : Slot) :
    status (p.evidence s)=.supported ↔
      (p.evidence s).isSome=true ∧ Available t p s ∧ Meaning t p s := by
  cases he : p.evidence s with
  | none => simp [he,status]
  | some b =>
    have ht := h.2.2.2.2.2.2 s b he
    cases b <;> simp_all [status]

noncomputable def evidenceFor (t : Task nf mf nb mb) (p : Packet nf nb)
    (mask : Slot → Bool) (s : Slot) : Option Bool := by
  classical
  exact if mask s=true ∧ Available t p s then some (decide (Meaning t p s)) else none

/-- Core production always uses the actual protocol run. Availability masks do
not manufacture missing target, budget, or law data. -/
noncomputable def produce (t : Task nf mf nb mb) (mask : Slot → Bool) : Packet nf nb := by
  classical
  let a:=t.actual
  let base:Packet nf nb:=⟨a.1,a.2,t.prior++a.2,sourceWord a.2,
    relativeWord t.native a.2,Protocol.workSum a.2,t.law.map (experiment t),fun _=>none⟩
  exact {base with evidence:=evidenceFor t base mask}

theorem C1_T5_constructor (t : Task nf mf nb mb) (mask : Slot → Bool)
    (hi:t.initialized) : Bound t (produce t mask) := by
  classical
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · apply (C1_T5_recorded_iff _ _).mpr
    exact ⟨hi,rfl⟩
  · intro ν hν
    cases hl:t.law with
    | none=>simp [produce,hl] at hν
    | some μ=>exact ⟨μ,rfl,by simpa [produce,hl] using hν.symm⟩
  · intro s b hb
    simp only [produce,evidenceFor] at hb
    split at hb
    · rename_i h
      have he:=Option.some.inj hb
      refine ⟨h.2,?_⟩
      subst b
      simp only [decide_eq_true_eq]
      rfl
    · contradiction

theorem C1_T5_requested_grade (t : Task nf mf nb mb) (p : Packet nf nb) (ss : List Slot) :
    Requested t p ss ↔ Bound t p ∧ ∀ s∈ss,status (p.evidence s)=.supported := by
  simp [Requested,status_supported]

def residuals (p : Packet nf nb) : List Slot :=
  ([.execution,.target,.interpretation,.access,.budget,.history,.statedLaw,
    .sampleCompatible,.conditionalContract] : List Slot).filter
      (fun s=>decide (status (p.evidence s)≠.supported))

theorem C1_T5_residual_exact (p : Packet nf nb) (s : Slot) :
    s∈residuals p ↔ status (p.evidence s)≠.supported := by
  cases s <;> simp [residuals]

theorem C1_T5_no_external_authentication (t : Task nf mf nb mb) (p : Packet nf nb)
    (r:Normalized) (h:normalize t p=some r) : r.externalAuthenticated=false := by
  classical
  unfold normalize at h
  split at h
  · cases Option.some.inj h; rfl
  · contradiction

end C1.Receipt
