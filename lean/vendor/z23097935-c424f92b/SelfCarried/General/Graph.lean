import SelfCarried.General.Provision
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T3.5: a graph edge is a rule with a single declared premise. -/
def Rules.graphEdge (Q : Rules C R) (a b : C) : Prop :=
  ∃ r, Q.premises r = {a} ∧ Q.output r = b

/-- D1-T3.5: with singleton premises, closure is ancestor reachability
from some seed. -/
theorem Rules.mem_reach_iff_graph_ancestor (Q : Rules C R)
    (hsingle : ∀ r, ∃ a, Q.premises r = {a}) (B : Finset C) (x : C) :
    x ∈ Q.Reach B ↔
      ∃ b ∈ B, Relation.ReflTransGen Q.graphEdge b x := by
  constructor
  · intro hx
    obtain ⟨d⟩ := (Q.mem_reach_iff_derivable B x).mp hx
    induction d with
    | seed c hc => exact ⟨c, hc, .refl⟩
    | rule F c hr children ih =>
        obtain ⟨r, hF, ho⟩ := hr
        obtain ⟨a, ha⟩ := hsingle r
        have hFa : F = {a} := hF.symm.trans ha
        let p : {x // x ∈ F} := ⟨a, hFa.symm ▸ (by simp)⟩
        have hp : a ∈ Q.Reach B :=
          (Q.mem_reach_iff_derivable B a).mpr ⟨children p⟩
        obtain ⟨b, hb, hpath⟩ := ih p hp
        exact ⟨b, hb, hpath.tail ⟨r, ha, ho⟩⟩
  · rintro ⟨b, hb, hpath⟩
    induction hpath with
    | refl => exact (Q.reach_extensive_closed B).1 hb
    | @tail mid last hac hcd ih =>
        obtain ⟨r, hp, ho⟩ := hcd
        have hclosed := (Q.reach_extensive_closed B).2
        apply hclosed {mid} last
        · exact ⟨r, hp, ho⟩
        · intro y hy
          have hyc : y = mid := by simpa using hy
          subst y
          exact ih

end SelfCarried
