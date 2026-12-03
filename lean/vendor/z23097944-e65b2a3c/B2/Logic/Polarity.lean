import B2.Language

/-! B2-T2: standard logical polarity, not an object-selection operation.
Predicates play the role of sets; no Mathlib or proof-search engine is required. -/
namespace B2.Logic
universe u v
variable {M : Type u} {L : Type v}

abbrev Included {A : Sort _} (S T : A → Prop) : Prop := ∀ a, S a → T a

def Th (sat : M → L → Prop) (S : M → Prop) (p : L) : Prop :=
  ∀ m, S m → sat m p

def Mod (sat : M → L → Prop) (Γ : L → Prop) (m : M) : Prop :=
  ∀ p, Γ p → sat m p

def StatementClosure (sat : M → L → Prop) (Γ : L → Prop) := Th sat (Mod sat Γ)
def ModelClosure (sat : M → L → Prop) (S : M → Prop) := Mod sat (Th sat S)

theorem B2_T2_polarity (sat : M → L → Prop) (S : M → Prop) (Γ : L → Prop) :
    Included Γ (Th sat S) ↔ Included S (Mod sat Γ) := by
  constructor
  · intro h m hm p hp; exact h p hp m hm
  · intro h p hp m hm; exact h m hm p hp

theorem th_antitone (sat : M → L → Prop) {S T : M → Prop} (h : Included S T) :
    Included (Th sat T) (Th sat S) := fun _ hp m hm => hp m (h m hm)

theorem mod_antitone (sat : M → L → Prop) {Γ Δ : L → Prop} (h : Included Γ Δ) :
    Included (Mod sat Δ) (Mod sat Γ) := fun _ hm p hp => hm p (h p hp)

theorem statement_extensive (sat : M → L → Prop) (Γ : L → Prop) :
    Included Γ (StatementClosure sat Γ) := fun p hp m hm => hm p hp

theorem model_extensive (sat : M → L → Prop) (S : M → Prop) :
    Included S (ModelClosure sat S) := fun m hm p hp => hp m hm

theorem statement_monotone (sat : M → L → Prop) {Γ Δ : L → Prop}
    (h : Included Γ Δ) : Included (StatementClosure sat Γ) (StatementClosure sat Δ) :=
  th_antitone sat (mod_antitone sat h)

theorem model_monotone (sat : M → L → Prop) {S T : M → Prop} (h : Included S T) :
    Included (ModelClosure sat S) (ModelClosure sat T) :=
  mod_antitone sat (th_antitone sat h)

theorem th_mod_th (sat : M → L → Prop) (S : M → Prop) :
    Th sat (Mod sat (Th sat S)) = Th sat S := by
  funext p
  apply propext
  constructor
  · intro h m hm; exact h m (model_extensive sat S m hm)
  · intro h m hm; exact hm p h

theorem mod_th_mod (sat : M → L → Prop) (Γ : L → Prop) :
    Mod sat (Th sat (Mod sat Γ)) = Mod sat Γ := by
  funext m
  apply propext
  constructor
  · intro h p hp; exact h p (statement_extensive sat Γ p hp)
  · intro h p hp; exact hp m h

theorem statement_idempotent (sat : M → L → Prop) (Γ : L → Prop) :
    StatementClosure sat (StatementClosure sat Γ) = StatementClosure sat Γ :=
  th_mod_th sat (Mod sat Γ)

theorem model_idempotent (sat : M → L → Prop) (S : M → Prop) :
    ModelClosure sat (ModelClosure sat S) = ModelClosure sat S :=
  mod_th_mod sat (Th sat S)

theorem th_empty (sat : M → L → Prop) (p : L) : Th sat (fun _ => False) p :=
  fun _ h => False.elim h

theorem mod_empty (sat : M → L → Prop) (m : M) : Mod sat (fun _ => False) m :=
  fun _ h => False.elim h

/-- A selected model may have more truths than the full theory's semantic closure. -/
theorem closure_true_in_selected_model (sat : M → L → Prop)
    (Γ : L → Prop) (m : M) (hm : Mod sat Γ m) :
    Included (StatementClosure sat Γ) (sat m) := fun _ hp => hp m hm

/-- The operational instance uses independently defined finite-run semantics. -/
def OperationalTh {σ : B2.Signature} (S : B2.Pointed σ → Prop) :
    B2.Formula σ → Prop := Th B2.Pointed.satisfies S

def OperationalMod {σ : B2.Signature} (Γ : B2.Formula σ → Prop) :
    B2.Pointed σ → Prop := Mod B2.Pointed.satisfies Γ

theorem operational_polarity {σ : B2.Signature} (S : B2.Pointed σ → Prop)
    (Γ : B2.Formula σ → Prop) :
    Included Γ (OperationalTh S) ↔ Included S (OperationalMod Γ) :=
  B2_T2_polarity B2.Pointed.satisfies S Γ

end B2.Logic
