import ResourceAccessibility.Oracle.Basic

namespace ResourceAccessibility.Oracle.Nonadaptive

/-- A nonadaptive program chooses its complete query list from the public input
before seeing any oracle answer. -/
structure Program (Input Query Output : Type) where
  queries : Input → List Query
  decide : Input → List Bool → Output

namespace Program

def eval {Input Query Output : Type}
    (oracle : Query → Bool) (p : Program Input Query Output) (x : Input) : Output :=
  p.decide x ((p.queries x).map oracle)

def queryCount {Input Query Output : Type}
    (p : Program Input Query Output) (x : Input) : Nat :=
  (p.queries x).length

end Program

/-- Nonadaptive accessibility under a pointwise list-length bound. -/
def AccessibleAt {Input Query Output : Type}
    (oracle : Query → Bool) (target : Input → Output) (bound : Nat) : Prop :=
  ∃ p : Program Input Query Output,
    (∀ x, p.eval oracle x = target x) ∧
    (∀ x, p.queryCount x ≤ bound)

theorem accessible_mono {Input Query Output : Type}
    {oracle : Query → Bool} {target : Input → Output} {b c : Nat}
    (h : AccessibleAt oracle target b) (hbc : b ≤ c) :
    AccessibleAt oracle target c := by
  rcases h with ⟨p, hp, hb⟩
  exact ⟨p, hp, fun x => Nat.le_trans (hb x) hbc⟩

end ResourceAccessibility.Oracle.Nonadaptive
