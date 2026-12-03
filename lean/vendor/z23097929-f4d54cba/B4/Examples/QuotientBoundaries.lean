import B4.Examples.OrderCosts

namespace B4

theorem body_work_positive (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb) :
    0 < (body c w t s v).charge.work := by
  cases v with
  | install k => simp only [body]; split <;> simp [succeed,fail] <;> omega
  | rollback => simp [body,succeed]
  | decide =>
    cases hk : modeKind s.mode with
    | none => simp [body,hk,fail]
    | some k =>
      simp only [body,hk]
      split
      · simp [fail]; omega
      · cases he : (eval c.environment w t s.«public» s.consumed k.code).outcome <;>
          simp [he,fail,succeed] <;> omega

theorem attempt_work_positive (c : Context) (w : World) (t : Nat) (s : Live) (r : Request) :
    0 < (attempt c w t s r).charge.work := by
  cases hp : preflight c s r with
  | some f => simp [attempt,hp,fail]
  | none => simpa only [attempt,hp] using body_work_positive c w t s r.verb

namespace Stationary

theorem zero_charge_endpoints {c : Context} {w : World} {s t : Summary}
    (p : QPath c w s t) (h : Charge.LE (pathCharge p) {}) : s=t := by
  cases p with
  | nil => rfl
  | @cons s m t e p =>
    have hz := h.2.2.1
    have hp := attempt_work_positive c w 0 (inflate s) e.request
    change (edgeCharge e).work + (pathCharge p).work ≤ 0 at hz
    change 0 < (edgeCharge e).work at hp
    omega

end Stationary

namespace OrderCosts
open ParetoGeometry
open Stationary

def targetGoal (u v : Bool) (q : Summary) : Prop := q = done false u v .sensor1

theorem goal_identity_free (u v : Bool) :
    BudgetTransport.Affordable (@Stationary.edgeCharge (Laboratory.context false) (Laboratory.fixture u v))
      (done false u v .sensor1) (targetGoal u v) {} :=
  ⟨_,.nil _,rfl,Charge.le_refl _⟩

theorem base_goal_not_free (u v : Bool) :
    ¬ BudgetTransport.Affordable (@Stationary.edgeCharge (Laboratory.context false) (Laboratory.fixture u v))
      (base u) (targetGoal u v) {} := by
  rintro ⟨t,p,ht,hc⟩
  have he := Stationary.zero_charge_endpoints p hc
  exact base_ne_goal u v (he.trans ht)

/-- SCC equality cannot make affordable budgets representative-independent. -/
theorem B4_T2_cost_not_on_order_quotient (u v : Bool) :
    ¬ ∃ f : Enablement.Class (SummaryEdge (Laboratory.context false) (Laboratory.fixture u v)) → Prop,
      ∀ q, f (Enablement.classOf _ q) ↔
      BudgetTransport.Affordable (@Stationary.edgeCharge (Laboratory.context false) (Laboratory.fixture u v)) q (targetGoal u v) {} := by
  rintro ⟨f,hf⟩
  have he := (Enablement.B4_T2_quotient _ _ _).2 (B4_T2_cycle u v)
  have hg := (hf (done false u v .sensor1)).2 (goal_identity_free u v)
  have hb : f (Enablement.classOf _ (base u)) := by simpa only [he] using hg
  exact base_goal_not_free u v ((hf (base u)).1 hb)

/-- A return of live organization cannot recover the incurred journal even at
its length projection. These are actual successful runs from the same start. -/
theorem B4_T2_history_not_on_quotient (u v : Bool) :
    ¬ ∃ f : Enablement.Class (SummaryEdge (Laboratory.context false) (Laboratory.fixture u v)) → Nat,
      ∀ rs : List Request,
      (run (Laboratory.context false) (Laboratory.fixture u v) (Laboratory.initial u) rs).fault=none →
      f (Enablement.classOf _ (project
        (run (Laboratory.context false) (Laboratory.fixture u v) (Laboratory.initial u) rs).live)) =
      (run (Laboratory.context false) (Laboratory.fixture u v) (Laboratory.initial u) rs).history.length := by
  rintro ⟨f,hf⟩
  have hz : f (Enablement.classOf _ (base u)) = 0 := by
    simpa [run,Laboratory.initial,base,project] using hf [] rfl
  have ready : (run (Laboratory.context false) (Laboratory.fixture u v) (Laboratory.initial u)
      (Laboratory.cycle .sensor1)).fault=none := by cases u <;> cases v <;> decide
  have hp := hf (Laboratory.cycle .sensor1) ready
  have restored := Laboratory.reusable_rollback u v .sensor1
  rw [restored.1,restored.2] at hp
  change f (Enablement.classOf _ (base u)) = 3 at hp
  rw [hz] at hp
  cases hp

/-- Actual full-charge zero connector control: the identity. No nonempty B4
attempt is relabeled as free just to produce a less trivial example. -/
theorem actual_zero_transport (u v : Bool) (T : Summary → Prop) (b : Charge) :
    BudgetTransport.Affordable (@Stationary.edgeCharge (Laboratory.context false) (Laboratory.fixture u v)) (base u) T b ↔
    BudgetTransport.Affordable (@Stationary.edgeCharge (Laboratory.context false) (Laboratory.fixture u v)) (base u) T b :=
  BudgetTransport.B4_T2_same_target _ (.nil _) (.nil _) rfl rfl T b

/-- A small genuine acyclic rank graph; executing its one/two stages has the
usual nonnegative price. This auxiliary order is not the full rollback graph. -/
inductive Up : Nat → Nat → Type where
  | next (n : Nat) : Up n (n+1)

theorem acyclic_reach {s t : Nat} (h : Enablement.Reach Up s t) : s≤t :=
  Enablement.reach_minimal Up (·≤·) (fun x=>Nat.le_refl x)
    (fun h g=>Nat.le_trans h g) (fun e=>by cases e; omega) h

theorem acyclic_antisymm {s t : Nat} (h : Enablement.Reach Up s t) (g : Enablement.Reach Up t s) : s=t :=
  Nat.le_antisymm (acyclic_reach h) (acyclic_reach g)

end OrderCosts
end B4
