import SixBirdsNeedles.AOR.RuleReflection
import SixBirdsNeedles.AOR.DefectStrata

/-!
A semantic certificate-accounting subsystem spanning all eight stratum tags.
`meaning` is the original obligation, and evidence validity implies that SAME
meaning. Closure registers dependencies and uses supplied evidence; it cannot
invent evidence. This kernel does not purport to implement every paper payload.
-/
namespace SixBirdsNeedles.AOR.EvidenceAudit

open SixBirdsNeedles.AOR.RuleClosure
open SixBirdsNeedles.AOR.RuleReflection
open SixBirdsNeedles.AOR.DefectStrata
universe u

structure AuditModel where
  Obligation : Type u
  Evidence : Type u
  stratum : Obligation → StratumName
  meaning : Obligation → Prop
  valid : Evidence → Obligation → Prop
  valid_sound : ∀ e o, valid e o → meaning o
  depends : Obligation → Obligation → Prop

inductive Fact (M : AuditModel.{u}) where
  | declared : M.Obligation → Fact M
  | registered : M.Obligation → Fact M
  | certificate : M.Evidence → M.Obligation → Fact M
  | discharged : M.Obligation → Fact M

inductive Rule (M : AuditModel.{u}) where
  | register : M.Obligation → Rule M
  | verify : M.Evidence → M.Obligation → Rule M
  | account : M.Obligation → Rule M
  | dependency (o d : M.Obligation) : M.depends o d → Rule M

def rules (M : AuditModel.{u}) : RuleSystem (Fact M) (Rule M) where
  premises
    | .register o => [.declared o]
    | .verify e o => [.certificate e o]
    | .account o => [.discharged o]
    | .dependency o _ _ => [.declared o]
  conclusion
    | .register o => .registered o
    | .verify _ o => .discharged o
    | .account o => .registered o
    | .dependency _ d _ => .declared d

def signature (M : AuditModel.{u}) : Signature.{u} where
  Fact := Fact M
  Rule := Rule M
  rules := rules M

def object (M : AuditModel.{u}) (S : Fact M → Prop) : AuditObject.{u} :=
  ⟨signature M, S⟩

/-- Declaration/registration are accounting facts; discharge retains its meaning. -/
def Interpreted (M : AuditModel.{u}) : Fact M → Prop
  | .declared _ => True
  | .registered _ => True
  | .certificate e o => M.valid e o
  | .discharged o => M.meaning o

theorem rules_sound (M : AuditModel.{u}) : Closed (rules M) (Interpreted M) := by
  intro r h
  cases r with
  | register o => trivial
  | verify e o => exact M.valid_sound e o (h (.certificate e o) (by simp [rules]))
  | account o => trivial
  | dependency o d hdep => trivial

theorem completion_semantic_sound (M : AuditModel.{u}) (S : Fact M → Prop)
    (hS : Below S (Interpreted M)) :
    Below (completion (rules M) S) (Interpreted M) :=
  completion_sound (rules M) hS (rules_sound M)

/-- The inferred ledger transports with real obligation/evidence maps. -/
structure ModelMap (M N : AuditModel.{u}) where
  obligation : M.Obligation → N.Obligation
  evidence : M.Evidence → N.Evidence
  stratum_preserved : ∀ o, N.stratum (obligation o) = M.stratum o
  meaning_preserved : ∀ o, M.meaning o → N.meaning (obligation o)
  valid_preserved : ∀ e o, M.valid e o → N.valid (evidence e) (obligation o)
  depends_preserved : ∀ o d, M.depends o d → N.depends (obligation o) (obligation d)

def ModelMap.fact {M N : AuditModel.{u}} (f : ModelMap M N) : Fact M → Fact N
  | .declared o => .declared (f.obligation o)
  | .registered o => .registered (f.obligation o)
  | .certificate e o => .certificate (f.evidence e) (f.obligation o)
  | .discharged o => .discharged (f.obligation o)

def ModelMap.rule {M N : AuditModel.{u}} (f : ModelMap M N) : Rule M → Rule N
  | .register o => .register (f.obligation o)
  | .verify e o => .verify (f.evidence e) (f.obligation o)
  | .account o => .account (f.obligation o)
  | .dependency o d h => .dependency (f.obligation o) (f.obligation d)
      (f.depends_preserved o d h)

def ModelMap.signatureMap {M N : AuditModel.{u}} (f : ModelMap M N) :
    SignatureMap (signature M) (signature N) where
  fact := f.fact
  rule := f.rule
  premises := by intro r; cases r <;> rfl
  conclusion := by intro r; cases r <;> rfl

theorem ModelMap.interpretation_preserved {M N : AuditModel.{u}} (f : ModelMap M N)
    (x : Fact M) (hx : Interpreted M x) : Interpreted N (f.fact x) := by
  cases x with
  | declared o => trivial
  | registered o => trivial
  | certificate e o => exact f.valid_preserved e o hx
  | discharged o => exact f.meaning_preserved o hx

/-- Rule closure has an independent, concrete ledger-level characterization. -/
def LedgerClosed (M : AuditModel.{u}) (S : Fact M → Prop) : Prop :=
  (∀ o, S (.declared o) → S (.registered o)) ∧
  (∀ e o, S (.certificate e o) → S (.discharged o)) ∧
  (∀ o, S (.discharged o) → S (.registered o)) ∧
  (∀ o d, M.depends o d → S (.declared o) → S (.declared d))

theorem closed_iff_ledger_closed (M : AuditModel.{u}) (S : Fact M → Prop) :
    Closed (rules M) S ↔ LedgerClosed M S := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      apply h (.register o)
      intro x hx
      have : x = .declared o := by simpa [rules] using hx
      exact this ▸ ho
    · intro e o ho
      apply h (.verify e o)
      intro x hx
      have : x = .certificate e o := by simpa [rules] using hx
      exact this ▸ ho
    · intro o ho
      apply h (.account o)
      intro x hx
      have : x = .discharged o := by simpa [rules] using hx
      exact this ▸ ho
    · intro o d hd ho
      apply h (.dependency o d hd)
      intro x hx
      have : x = .declared o := by simpa [rules] using hx
      exact this ▸ ho
  · rintro ⟨hr, hv, ha, hd⟩ r h
    cases r with
    | register o => exact hr o (h _ (by simp [rules]))
    | verify e o => exact hv e o (h _ (by simp [rules]))
    | account o => exact ha o (h _ (by simp [rules]))
    | dependency o d hdep => exact hd o d hdep (h _ (by simp [rules]))

/-- An invariant retaining the origin of every certificate and discharge. -/
def EvidenceOrigin (M : AuditModel.{u}) (S : Fact M → Prop) : Fact M → Prop
  | .certificate e o => S (.certificate e o)
  | .discharged o => S (.discharged o) ∨ ∃ e, S (.certificate e o)
  | _ => True

theorem evidence_origin_closed (M : AuditModel.{u}) (S : Fact M → Prop) :
    Closed (rules M) (EvidenceOrigin M S) := by
  intro r h
  cases r with
  | register o => trivial
  | verify e o => exact Or.inr ⟨e, h (.certificate e o) (by simp [rules])⟩
  | account o => trivial
  | dependency o d hdep => trivial

theorem seed_has_origin (M : AuditModel.{u}) (S : Fact M → Prop) :
    Below S (EvidenceOrigin M S) := by
  intro x hx
  cases x with
  | declared o => trivial
  | registered o => trivial
  | certificate e o => exact hx
  | discharged o => exact Or.inl hx

theorem certificate_iff_seed (M : AuditModel.{u}) (S : Fact M → Prop)
    (e : M.Evidence) (o : M.Obligation) :
    completion (rules M) S (.certificate e o) ↔ S (.certificate e o) := by
  constructor
  · exact completion_le (rules M) (seed_has_origin M S) (evidence_origin_closed M S) _
  · exact seed_le_completion (rules M) S _

theorem discharge_iff_evidence (M : AuditModel.{u}) (S : Fact M → Prop)
    (o : M.Obligation) :
    completion (rules M) S (.discharged o) ↔
      S (.discharged o) ∨ ∃ e, S (.certificate e o) := by
  constructor
  · exact completion_le (rules M) (seed_has_origin M S) (evidence_origin_closed M S) _
  · intro h
    rcases h with h | ⟨e, he⟩
    · exact seed_le_completion (rules M) S _ h
    · apply completion_closed (rules M) S (.verify e o)
      intro x hx
      have : x = .certificate e o := by simpa [rules] using hx
      subst x
      exact seed_le_completion (rules M) S _ he

/-- Semantic discharge is stronger than inference-closure of the ledger. -/
def FullyDischarged (M : AuditModel.{u}) (S : Fact M → Prop) : Prop :=
  ∀ o, S (.declared o) → S (.discharged o)

def EvidenceReady (M : AuditModel.{u}) (S : Fact M → Prop) : Prop :=
  ∀ o, completion (rules M) S (.declared o) →
    S (.discharged o) ∨ ∃ e, S (.certificate e o)

theorem completion_fullyDischarged_iff (M : AuditModel.{u}) (S : Fact M → Prop) :
    FullyDischarged M (completion (rules M) S) ↔ EvidenceReady M S := by
  constructor
  · intro h o ho
    exact (discharge_iff_evidence M S o).mp (h o ho)
  · intro h o ho
    exact (discharge_iff_evidence M S o).mpr (h o ho)

/-- Uniform in the stratum tag. Instantiating each paper stratum still requires
its actual meaning and certificate semantics; tags alone do not supply them. -/
theorem all_strata_sound (M : AuditModel.{u}) (S : Fact M → Prop)
    (hSound : Below S (Interpreted M)) (hReady : EvidenceReady M S)
    (s : StratumName) (o : M.Obligation) (_hs : M.stratum o = s)
    (hDeclared : completion (rules M) S (.declared o)) : M.meaning o := by
  exact completion_semantic_sound M S hSound (.discharged o)
    ((completion_fullyDischarged_iff M S).mpr hReady o hDeclared)

theorem false_obligation_stays_open (M : AuditModel.{u}) (S : Fact M → Prop)
    (hSound : Below S (Interpreted M)) (o : M.Obligation)
    (hFalse : ¬ M.meaning o) : ¬ completion (rules M) S (.discharged o) := by
  intro h
  exact hFalse (completion_semantic_sound M S hSound (.discharged o) h)

/-- A concrete valid certificate and a genuinely false, still-registered obligation. -/
def exampleModel : AuditModel where
  Obligation := Bool
  Evidence := Unit
  stratum := fun _ => .constraint
  meaning := fun o => o = true
  valid := fun _ o => o = true
  valid_sound := fun _ _ h => h
  depends := fun _ _ => False

def exampleSeed : Fact exampleModel → Prop
  | .declared _ => True
  | .certificate _ o => o = true
  | _ => False

theorem exampleSeed_sound : Below exampleSeed (Interpreted exampleModel) := by
  intro x hx
  cases x with
  | declared o => trivial
  | registered o => exact False.elim hx
  | certificate e o => exact hx
  | discharged o => exact False.elim hx

theorem example_supported_discharged :
    completion (rules exampleModel) exampleSeed (.discharged true) :=
  (discharge_iff_evidence exampleModel exampleSeed true).mpr (Or.inr ⟨(), rfl⟩)

theorem example_false_not_discharged :
    ¬ completion (rules exampleModel) exampleSeed (.discharged false) := by
  apply false_obligation_stays_open exampleModel exampleSeed exampleSeed_sound false
  simp [exampleModel]

theorem example_false_registered :
    completion (rules exampleModel) exampleSeed (.registered false) := by
  apply completion_closed (rules exampleModel) exampleSeed (.register false)
  intro x hx
  have : x = .declared false := by simpa [rules] using hx
  subst x
  exact seed_le_completion (rules exampleModel) exampleSeed _ True.intro

/-- Actual nonzero residual budgets: a witness is a natural-number slack. -/
abbrev scalarBudgetModel : AuditModel where
  Obligation := Nat × Nat
  Evidence := Nat
  stratum := fun _ => .residual
  meaning := fun o => o.1 ≤ o.2
  valid := fun e o => o.1 + e = o.2
  valid_sound := by intro e o h; omega
  depends := fun _ _ => False

def scalarBudgetSeed : Fact scalarBudgetModel → Prop
  | .declared o => o = (2, 5) ∨ o = (5, 2)
  | .certificate e o => e = 3 ∧ o = (2, 5)
  | _ => False

theorem scalarBudgetSeed_sound : Below scalarBudgetSeed (Interpreted scalarBudgetModel) := by
  intro x hx
  cases x with
  | declared o => trivial
  | registered o => exact False.elim hx
  | certificate e o =>
      obtain ⟨rfl, rfl⟩ := hx
      rfl
  | discharged o => exact False.elim hx

theorem nonzero_budget_discharged :
    completion (rules scalarBudgetModel) scalarBudgetSeed (.discharged (2, 5)) :=
  (discharge_iff_evidence scalarBudgetModel scalarBudgetSeed (2, 5)).mpr
    (Or.inr ⟨3, rfl, rfl⟩)

theorem false_budget_not_discharged :
    ¬ completion (rules scalarBudgetModel) scalarBudgetSeed (.discharged (5, 2)) := by
  apply false_obligation_stays_open scalarBudgetModel scalarBudgetSeed scalarBudgetSeed_sound (5, 2)
  decide

/-- A real semantic transport: scale costs, budgets and slack by two. -/
def doubleBudgets : ModelMap scalarBudgetModel scalarBudgetModel where
  obligation := fun o => (2 * o.1, 2 * o.2)
  evidence := fun e => 2 * e
  stratum_preserved := fun _ => rfl
  meaning_preserved := by intro o h; change o.1 ≤ o.2 at h; change 2 * o.1 ≤ 2 * o.2; omega
  valid_preserved := by intro e o h; change o.1 + e = o.2 at h; change 2 * o.1 + 2 * e = 2 * o.2; omega
  depends_preserved := by intro o d h; exact False.elim h

end SixBirdsNeedles.AOR.EvidenceAudit
