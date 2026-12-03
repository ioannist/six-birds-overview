import EffectiveReceipts.Closure
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

namespace SelfCarried

/-- D1-D1: a finite rule system with declared premises, output, and named realizer. -/
structure Rules (C R : Type) [Fintype C] [Fintype R] where
  premises : R → Finset C
  output : R → C
  realizer : R → C

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-D1: realized premises include the rule's realizer. -/
def Rules.realizedPremises (Q : Rules C R) (r : R) : Finset C :=
  Q.premises r ∪ {Q.realizer r}

/-- D1-D1: a declared-free rule has no declared premises. -/
def Rules.Free (Q : Rules C R) (r : R) : Prop := Q.premises r = ∅

/-- D1-D2: one-round declared production. -/
def Rules.G (Q : Rules C R) (S : Finset C) : Finset C :=
  (Finset.univ.filter fun r => Q.premises r ⊆ S).image Q.output

/-- D1-D2: one-round realized production. -/
def Rules.Gplus (Q : Rules C R) (S : Finset C) : Finset C :=
  (Finset.univ.filter fun r => Q.realizedPremises r ⊆ S).image Q.output

/-- D1-D3/I1: P12 rule system induced by declared premises. -/
def Rules.declaredP12 (Q : Rules C R) : EffectiveReceipts.RuleSystem C :=
  fun F x => ∃ r, Q.premises r = F ∧ Q.output r = x

/-- D1-D3/I1: P12 rule system induced by realized premises. -/
def Rules.realizedP12 (Q : Rules C R) : EffectiveReceipts.RuleSystem C :=
  fun F x => ∃ r, Q.realizedPremises r = F ∧ Q.output r = x

/-- D1-D3/I2: declared reachability is P12 closure. -/
def Rules.Reach (Q : Rules C R) (B : Finset C) : Set C :=
  EffectiveReceipts.closure Q.declaredP12 (↑B : Set C)

/-- D1-D3/I2: realized reachability is P12 closure. -/
def Rules.ReachPlus (Q : Rules C R) (B : Finset C) : Set C :=
  EffectiveReceipts.closure Q.realizedP12 (↑B : Set C)

/-- D1-D3: declared finite stages, using the equivalent inflationary recurrence. -/
def Rules.stage (Q : Rules C R) (B : Finset C) : Nat → Finset C
  | 0 => B
  | n + 1 => Q.stage B n ∪ Q.G (Q.stage B n)

/-- D1-D3: realized finite stages. -/
def Rules.stagePlus (Q : Rules C R) (B : Finset C) : Nat → Finset C
  | 0 => B
  | n + 1 => Q.stagePlus B n ∪ Q.Gplus (Q.stagePlus B n)

/-- D1-D3: computable finite closure by at most `|C|` strict additions. -/
def Rules.reachFinset (Q : Rules C R) (B : Finset C) : Finset C :=
  Q.stage B (Fintype.card C)

/-- D1-D3: computable realized finite closure. -/
def Rules.reachPlusFinset (Q : Rules C R) (B : Finset C) : Finset C :=
  Q.stagePlus B (Fintype.card C)

/-- D1-D4: declared self-support. -/
def Rules.SelfSupporting (Q : Rules C R) (S : Finset C) : Prop := S ⊆ Q.G S

/-- D1-D4: realized self-support. -/
def Rules.RealizedSelfSupporting (Q : Rules C R) (S : Finset C) : Prop := S ⊆ Q.Gplus S

instance (Q : Rules C R) (S : Finset C) : Decidable (Q.SelfSupporting S) :=
  inferInstanceAs (Decidable (S ⊆ Q.G S))

instance (Q : Rules C R) (S : Finset C) : Decidable (Q.RealizedSelfSupporting S) :=
  inferInstanceAs (Decidable (S ⊆ Q.Gplus S))

/-- D1-D4: declared closure. -/
def Rules.Closed (Q : Rules C R) (S : Finset C) : Prop := Q.G S ⊆ S

/-- D1-D4: a set both declared-self-supporting and declared-closed. -/
def Rules.ClosedSelfSupporting (Q : Rules C R) (S : Finset C) : Prop :=
  Q.SelfSupporting S ∧ Q.Closed S

/-- D1-D4: union of all declared self-supporting sets. -/
def Rules.Sup (Q : Rules C R) : Finset C :=
  (Finset.univ.filter (fun S : Finset C => Q.SelfSupporting S)).biUnion id

/-- D1-D4: union of all realized self-supporting sets. -/
def Rules.SupPlus (Q : Rules C R) : Finset C :=
  (Finset.univ.filter (fun S : Finset C => Q.RealizedSelfSupporting S)).biUnion id

/-- D1-D4: union of realized self-supporting subsets of realized reachability. -/
def Rules.Sstar (Q : Rules C R) (B : Finset C) : Finset C :=
  (Finset.univ.filter (fun S : Finset C =>
    S ⊆ Q.reachPlusFinset B ∧ Q.RealizedSelfSupporting S)).biUnion id

/-- D1-D5: every rule producing into a siphon has a declared premise there. -/
def Rules.Siphon (Q : Rules C R) (X : Finset C) : Prop :=
  ∀ r, Q.output r ∈ X → (Q.premises r ∩ X).Nonempty

/-- D1-D5: the realized-premise variant of a siphon. -/
def Rules.RealizedSiphon (Q : Rules C R) (X : Finset C) : Prop :=
  ∀ r, Q.output r ∈ X → (Q.realizedPremises r ∩ X).Nonempty

end SelfCarried
