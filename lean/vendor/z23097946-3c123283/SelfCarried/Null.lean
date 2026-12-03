import SelfCarried.Bootstrap
import SelfCarried.Reachability

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-D10: no capability inhabits the carrier. -/
def EmptyCarrier (C : Type) : Prop := ∀ _ : C, False

/-- D1-D10: the seed is empty. -/
def EmptySeed (B : Finset C) : Prop := B = ∅

/-- D1-D10: precisely one capability inhabits the carrier. -/
def OnePoint (C : Type) : Prop := ∃ c : C, ∀ d : C, d = c

/-- D1-D10: the accepted-audit component is empty. -/
def EmptyEvidence {A : AuditData C} (D : Completion A) : Prop := D.Ev = ∅

/-- D1-T6.1: an empty carrier has an empty seed. -/
theorem emptyCarrier_implies_emptySeed (B : Finset C) (h : EmptyCarrier C) :
    EmptySeed B := by
  ext c
  exact False.elim (h c)

/-- D1-T6.1: an empty carrier has no accepted audits. -/
theorem emptyCarrier_implies_emptyEvidence {A : AuditData C} (D : Completion A)
    (h : EmptyCarrier C) : EmptyEvidence D := by
  ext p
  exact False.elim (h p.1)

/-- D1-T6.1: an empty carrier cannot be one-point. -/
theorem emptyCarrier_not_onePoint (h : EmptyCarrier C) : ¬ OnePoint C := by
  rintro ⟨c, _⟩
  exact h c

/-- D1-T6.1: strict ascent on a one-point carrier excludes accepted audits. -/
theorem onePoint_strictAscent_emptyEvidence {A : AuditData C} (D : Completion A)
    (hone : OnePoint C) (hasc : A.StrictAscent) : EmptyEvidence D := by
  obtain ⟨c, hc⟩ := hone
  ext p
  simp
  intro hp
  have hav : p ∈ A.Aud := D.available_permitted (D.accepted_available hp)
  have h := hasc p.1 p.2 hav
  simpa [hc p.1, hc p.2] using h

/-- D1-T6.6: the empty set is declared-closed exactly when no rule is free. -/
theorem Rules.empty_closed_iff_no_free (Q : Rules C R) :
    Q.Closed ∅ ↔ ∀ r, ¬ Q.Free r := by
  constructor
  · intro h r hr
    have hm : Q.output r ∈ Q.G ∅ := by
      apply Finset.mem_image.mpr
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_empty.mpr hr⟩, rfl⟩
    simpa using h hm
  · intro h
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hp : Q.premises r ⊆ (∅ : Finset C) := (Finset.mem_filter.mp hr).2
    exact False.elim (h r (Finset.subset_empty.mp hp))

/-- D1-T6.6: the empty set is realized-closed for every rule system. -/
theorem Rules.empty_realized_closed (Q : Rules C R) : Q.Gplus ∅ ⊆ ∅ := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  have hp := (Finset.mem_filter.mp hr).2
  have hm : Q.realizer r ∈ Q.realizedPremises r := by simp [Rules.realizedPremises]
  exact False.elim (by simpa using hp hm)

end SelfCarried
