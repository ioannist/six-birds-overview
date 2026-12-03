import SixBirdsNeedles.AOR.WitnessOperations

/-! A concrete consumer of the revised kernel. Budget classification constructs
an honest success or rejection certificate. Addition derives a new bound from
two stored bounds. An accounted rejection does not deliver a budget theorem. -/
namespace SixBirdsNeedles.AOR.BudgetOperations
open SixBirdsNeedles.AOR
open AuditKernel WitnessOperations

abbrev Request := Nat × Nat
inductive Status where
  | zero | budgeted | blocked
  deriving DecidableEq

def Payload (r : Request) : Status → Type
  | .zero => PLift (r.1 = 0)
  | .budgeted => { slack : Nat // r.1 + slack = r.2 }
  | .blocked => PLift (r.2 < r.1)

def Readout (r : Request) : Status → Prop
  | .zero => r.1 = 0
  | .budgeted => r.1 ≤ r.2
  | .blocked => r.2 < r.1

abbrev theory : Theory where
  Record := Request
  stratum := fun _ => .residual
  Status := fun _ => Status
  Payload := Payload
  readout := Readout
  payload_sound := by
    intro r s p
    cases s with
    | zero => exact p.down
    | budgeted => have h := p.property; change r.1 ≤ r.2; omega
    | blocked => exact p.down
  depends := fun _ _ => False

abbrev emptyState : State theory := ⟨fun _ => False, fun _ => False⟩

def classify (r : Request) : Certificate theory :=
  if h : r.1 ≤ r.2 then ⟨r, .budgeted, r.2 - r.1, by omega⟩
  else ⟨r, .blocked, ⟨by omega⟩⟩

theorem classify_record (r : Request) : (classify r).1 = r := by
  unfold classify
  split <;> rfl

def classifier : Operation theory where
  Input := fun _ => Request
  run := fun _ r => ⟨[r], [classify r]⟩

abbrev classified (r : Request) := applyBatch emptyState (classifier.run emptyState r)

theorem classified_reach_iff (r a : Request) : Reach (classified r) a ↔ a = r := by
  rw [reach_without_dependencies (classified r) (by intro a b h; cases h)]
  simp [classified, applyBatch, classifier, emptyState]

theorem classified_accounted (r : Request) : Accounted (classified r) := by
  intro a ha
  have he := (classified_reach_iff r a).mp ha
  subst a
  apply (paid_after_iff emptyState (classifier.run emptyState r) r).mpr
  exact Or.inr ⟨classify r, by simp [classifier], classify_record r⟩

def boundPolicy : Policy theory (fun r => r.1 ≤ r.2) where
  accepts := fun _ s => s = .zero ∨ s = .budgeted
  sound := by
    intro r s ha hr
    rcases ha with h | h
    · subst s; change r.1 = 0 at hr; omega
    · subst s; exact hr

theorem classified_delivery_iff (r : Request) :
    Delivered boundPolicy (classified r) r ↔ r.1 ≤ r.2 := by
  constructor
  · exact delivery_sound boundPolicy (classified r) r
  · intro h
    refine ⟨(classified_reach_iff r r).mpr rfl, .budgeted, ⟨r.2-r.1, by omega⟩, ?_, Or.inr rfl⟩
    apply Or.inr
    simp [classifier, classify, h]

/-- Accounted audit, persistent record, and a rejected application target. -/
theorem blocked_is_accounted_not_delivered :
    Accounted (classified (5,2)) ∧
    Nonempty (Persistent (classified (5,2))) ∧
    ¬ Delivered boundPolicy (classified (5,2)) (5,2) := by
  refine ⟨classified_accounted _, ⟨⟨(5,2), (classified_reach_iff _ _).mpr rfl⟩⟩, ?_⟩
  intro h
  have hf := (classified_delivery_iff (5,2)).mp h
  contradiction

/-- Inputs include the exact two stored certificates used by the derivation. -/
structure AddInput (S : State theory) where
  left : Request
  right : Request
  leftPayload : Payload left .budgeted
  rightPayload : Payload right .budgeted
  leftStored : S.supplied ⟨left, .budgeted, leftPayload⟩
  rightStored : S.supplied ⟨right, .budgeted, rightPayload⟩

def addRequest {S : State theory} (i : AddInput S) : Request :=
  (i.left.1 + i.right.1, i.left.2 + i.right.2)

/-- New evidence is actually computed from both input slack witnesses. -/
def addCertificate {S : State theory} (i : AddInput S) : Certificate theory :=
  ⟨addRequest i, .budgeted, i.leftPayload.val + i.rightPayload.val, by
    have hl := i.leftPayload.property
    have hr := i.rightPayload.property
    change i.left.1 + i.right.1 + (i.leftPayload.val + i.rightPayload.val) = i.left.2 + i.right.2
    omega⟩

def addition : Operation theory where
  Input := AddInput
  run := fun _ i => ⟨[addRequest i], [addCertificate i]⟩

theorem addition_delivers (S : State theory) (i : AddInput S) :
    Delivered boundPolicy (applyBatch S (addition.run S i)) (addRequest i) := by
  refine ⟨.root (Or.inr (by simp [addition])), .budgeted, (addCertificate i).2.2, ?_, Or.inr rfl⟩
  exact Or.inr (List.Mem.head _)

theorem addition_original_bound (S : State theory) (i : AddInput S) :
    i.left.1 + i.right.1 ≤ i.left.2 + i.right.2 :=
  delivery_sound boundPolicy _ _ (addition_delivers S i)

/-- A rejected budget cannot furnish the valid budget payload required by
addition, even though its classifier state is fully accounted. -/
theorem blocked_cannot_feed_addition (S : State theory) (i : AddInput S) : i.left ≠ (5,2) := by
  intro h
  have hp := theory.payload_sound i.left .budgeted i.leftPayload
  change i.left.1 ≤ i.left.2 at hp
  rw [h] at hp
  contradiction

/-- A complete two-operation input construction, starting with no evidence. -/
abbrev prepared : State theory := applyBatch
  (applyBatch emptyState (classifier.run emptyState (2,5)))
  (classifier.run (applyBatch emptyState (classifier.run emptyState (2,5))) (3,7))

def preparedInput : AddInput prepared where
  left := (2,5)
  right := (3,7)
  leftPayload := ⟨3, rfl⟩
  rightPayload := ⟨4, rfl⟩
  leftStored := Or.inl (Or.inr (List.Mem.head _))
  rightStored := Or.inr (List.Mem.head _)

theorem constructed_addition_delivery :
    Delivered boundPolicy (applyBatch prepared (addition.run prepared preparedInput)) (5,12) :=
  addition_delivers prepared preparedInput

theorem constructed_addition_slack : (addCertificate preparedInput).2.2.val = 7 := rfl

end SixBirdsNeedles.AOR.BudgetOperations
