import EffectiveReceipts.Receipt.Lift

namespace EffectiveReceipts.Receipt

/-- Logical postorder, not an assertion that a physical execution occurred.
Every entry of the LIST order contributes its complete child history. -/
def logicalHistory {G B W} {P : @SourcingPolicy G B W} :
    {r : Nat} → ReceiptDerivation P r → List NodeEvent
  | _,.seed _ _ e _ => [e]
  | _,.rule _ _ _ order _ child e _ =>
      (order.map (fun p=>logicalHistory (child p))).flatten ++ [e]

def originHistory {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) : List Origin :=
  ((logicalHistory d).map NodeEvent.origins).flatten

def AppendOnly {α : Type*} (old new : List α) : Prop := ∃tail,new=old++tail

theorem append_refl {α} (h : List α) : AppendOnly h h := ⟨[],by simp⟩

theorem append_trans {α} {h k l : List α} (hk : AppendOnly h k) (kl : AppendOnly k l) :
    AppendOnly h l := by
  rcases hk with ⟨u,rfl⟩; rcases kl with ⟨v,rfl⟩
  exact ⟨u++v,by simp [List.append_assoc]⟩

theorem occurrence_preserved {α} {old new : List α} (h : AppendOnly old new)
    {e} (he:e∈old) : e∈new := by
  rcases h with ⟨tail,rfl⟩; exact List.mem_append_left _ he

theorem child_history_retained {G B W} {P : @SourcingPolicy G B W}
    (F r w o cover child e binding) (p : {x // x∈F}) {a}
    (ha : a∈logicalHistory (child p)) :
    a∈logicalHistory (@ReceiptDerivation.rule G B W P F r w o cover child e binding) := by
  simp only [logicalHistory,List.mem_append,List.mem_flatten,List.mem_map]
  exact Or.inl ⟨logicalHistory (child p),⟨p,cover p,rfl⟩,ha⟩

theorem node_history_retained {G B W} {P : @SourcingPolicy G B W}
    (F r w o cover child e binding) :
    e∈logicalHistory (@ReceiptDerivation.rule G B W P F r w o cover child e binding) := by
  simp [logicalHistory]

theorem origins_preserved {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) {ev : NodeEvent} (hev : ev∈logicalHistory d)
    {a : Origin} (ha : a∈ev.origins) : a∈originHistory d := by
  exact List.mem_flatten.mpr ⟨ev.origins,List.mem_map.mpr ⟨ev,hev,rfl⟩,ha⟩

inductive Disposition where
  | recorded | executed | failed | revoked | compiled
  deriving DecidableEq, Repr

/-- Raw event data do not construct the separate witnessed occurrence below. -/
structure HistoricalEvent where
  eventId : Nat
  item : Nat
  disposition : Disposition
  source : SourceRef
  deriving DecidableEq, Repr

structure HistoricalReceipt (item : Nat) where
  entries : List HistoricalEvent
  subjectBound : ∀e∈entries,e.item=item

def HistoricalReceipt.append {item} (h : HistoricalReceipt item)
    (e : HistoricalEvent) (he:e.item=item) : HistoricalReceipt item :=
  ⟨h.entries++[e],by
    intro a ha; rcases List.mem_append.mp ha with ho|hn
    · exact h.subjectBound a ho
    · have ha : a=e := List.mem_singleton.mp hn
      simpa only [ha] using he⟩

theorem append_record_preserves {item} (h : HistoricalReceipt item) (e) (he:e.item=item) :
    AppendOnly h.entries (h.append e he).entries := ⟨[e],rfl⟩

/-- The external occurrence predicate is not supplied by logical proof data. -/
structure WitnessedOccurrence (Occurred : HistoricalEvent → Prop) (item : Nat) where
  event : HistoricalEvent
  subject : event.item=item
  execution : event.disposition=.executed
  witness : Occurred event

structure PublicCredit (Occurred : HistoricalEvent → Prop) (item : Nat) where
  occurrence : WitnessedOccurrence Occurred item
  authorized : Prop
  authorization : authorized
  inventoryComplete : Prop
  inventory : inventoryComplete

theorem no_public_credit_without_occurrence {Occurred item}
    (h : ∀e,¬Occurred e) : ¬Nonempty (PublicCredit Occurred item) := by
  rintro ⟨c⟩; exact h c.occurrence.event c.occurrence.witness
end EffectiveReceipts.Receipt
