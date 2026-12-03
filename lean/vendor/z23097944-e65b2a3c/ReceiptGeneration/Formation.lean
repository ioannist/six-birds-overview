import ReceiptGeneration.Doctrine
import Lean.Elab.Tactic.Omega

namespace ReceiptGeneration
universe u v
variable {U : Type u}

/-- Finite maximum, including arity zero. -/
def finiteMax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (f ⟨n, Nat.lt_succ_self n⟩)
      (finiteMax n (fun i => f ⟨i.val, Nat.lt.step i.isLt⟩))

theorem le_finiteMax {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finiteMax n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · have e : (⟨i.val, Nat.lt.step h⟩ : Fin (n+1)) = i := Fin.ext rfl
      have z := ih (fun j : Fin n => f ⟨j.val, Nat.lt.step j.isLt⟩) ⟨i.val,h⟩
      have z' := Nat.le_trans z (Nat.le_max_right (f ⟨n,Nat.lt_succ_self n⟩) _)
      simpa only [finiteMax, e] using z'
    · have hi : i = ⟨n,Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h)
      subst i
      exact Nat.le_max_left _ _

theorem finiteMax_le {n : Nat} (f : Fin n → Nat) (b : Nat)
    (h : ∀ i, f i ≤ b) : finiteMax n f ≤ b := by
  induction n with
  | zero => exact Nat.zero_le b
  | succ n ih =>
      have h1 := h ⟨n,Nat.lt_succ_self n⟩
      have h2 := ih (fun i => f ⟨i.val,Nat.lt.step i.isLt⟩)
          (fun i => h ⟨i.val,Nat.lt.step i.isLt⟩)
      simp only [finiteMax]
      omega

inductive Derivation (G : RuleGrammar U) (B : U → Prop) : U → Type u where
  | seed (x : U) (given : B x) : Derivation G B x
  | rule (r : G.Token) (admitted : G.allowed r)
      (children : (i : Fin (G.inputs r).length) →
        Derivation G B ((G.inputs r).get i)) : Derivation G B (G.output r)

def Derivable (G : RuleGrammar U) (B : U → Prop) (x : U) : Prop :=
  Nonempty (Derivation G B x)

def Stage (G : RuleGrammar U) (B : U → Prop) : Nat → U → Prop
  | 0 => B
  | n+1 => fun x => Stage G B n x ∨ ∃ r, G.allowed r ∧ G.output r = x ∧
      ∀ i : Fin (G.inputs r).length, Stage G B n ((G.inputs r).get i)

def Closure (G : RuleGrammar U) (B : U → Prop) (x : U) : Prop :=
  ∃ n, Stage G B n x

def RuleClosed (G : RuleGrammar U) (X : U → Prop) : Prop :=
  ∀ r, G.allowed r → (∀ i : Fin (G.inputs r).length, X ((G.inputs r).get i)) → X (G.output r)

theorem stage_step (G : RuleGrammar U) (B : U → Prop) (n : Nat) :
    ∀ x, Stage G B n x → Stage G B (n+1) x := fun _ h => Or.inl h

theorem stage_mono (G : RuleGrammar U) (B : U → Prop) {m n : Nat}
    (h : m ≤ n) : ∀ x, Stage G B m x → Stage G B n x := by
  induction h with
  | refl => exact fun _ hx => hx
  | @step n h ih => exact fun x hx => stage_step G B n x (ih x hx)

namespace Derivation
variable {G : RuleGrammar U} {B C : U → Prop}

def height : {x : U} → Derivation G B x → Nat
  | _, .seed _ _ => 0
  | _, .rule r _ ds => finiteMax _ (fun i => height (ds i)) + 1

theorem at_height {x : U} (d : Derivation G B x) : Stage G B d.height x := by
  induction d with
  | seed x hb => exact hb
  | rule r hr ds ih =>
      exact Or.inr ⟨r,hr,rfl,fun i =>
        stage_mono G B (le_finiteMax (fun j => (ds j).height) i) _ (ih i)⟩

def seedSupport : {x : U} → Derivation G B x → List U
  | _, .seed x _ => [x]
  | _, .rule r _ ds => (List.finRange (G.inputs r).length).flatMap (fun i => seedSupport (ds i))

theorem support_valid {x : U} (d : Derivation G B x) :
    ∀ y, y ∈ d.seedSupport → B y := by
  induction d with
  | seed x hx =>
      intro y hy
      have : y = x := by simpa [seedSupport] using hy
      simpa [this] using hx
  | rule r hr ds ih =>
      intro y hy
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hy
      exact ih i y hi

def rebase : {x : U} → (d : Derivation G B x) →
    (∀ y, y ∈ d.seedSupport → C y) → Derivation G C x
  | _, .seed x hx, h => .seed x (h x (by simp [seedSupport]))
  | _, .rule r hr ds, h => .rule r hr (fun i =>
      rebase (ds i) (fun y hy => h y
        (List.mem_flatMap.mpr ⟨i, by simp, hy⟩)))

def mapSeeds (h : ∀ x, B x → C x) : {x : U} → Derivation G B x → Derivation G C x
  | _, .seed x hb => .seed x (h x hb)
  | _, .rule r hr ds => .rule r hr (fun i => mapSeeds h (ds i))

theorem sound {x : U} (d : Derivation G B x) {X : U → Prop}
    (hb : ∀ y, B y → X y) (hc : RuleClosed G X) : X x := by
  induction d with
  | seed y hy => exact hb y hy
  | rule r hr ds ih => exact hc r hr ih

end Derivation

theorem RG_T1_stages (G : RuleGrammar U) (B : U → Prop) (n : Nat) (x : U) :
    Stage G B n x ↔ ∃ d : Derivation G B x, d.height ≤ n := by
  classical
  constructor
  · intro hx
    induction n generalizing x with
    | zero => exact ⟨.seed x hx, Nat.le_refl 0⟩
    | succ n ih =>
        rcases hx with old | ⟨r,hr,he,hp⟩
        · obtain ⟨d,hd⟩ := ih x old
          exact ⟨d, Nat.le_trans hd (Nat.le_succ n)⟩
        · subst x
          let ds := fun i : Fin (G.inputs r).length => Classical.choose (ih _ (hp i))
          refine ⟨.rule r hr ds, ?_⟩
          exact Nat.add_le_add_right
            (finiteMax_le _ n (fun i => Classical.choose_spec (ih _ (hp i)))) 1
  · rintro ⟨d,hd⟩
    exact stage_mono G B hd x d.at_height

theorem closure_iff_derivable (G : RuleGrammar U) (B : U → Prop) (x : U) :
    Closure G B x ↔ Derivable G B x := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨d,_⟩ := (RG_T1_stages G B n x).mp hn
    exact ⟨d⟩
  · rintro ⟨d⟩
    exact ⟨d.height,d.at_height⟩

theorem RG_T1_support {G : RuleGrammar U} {B : U → Prop} {x : U}
    (d : Derivation G B x) :
    (∀ y, y ∈ d.seedSupport → B y) ∧
    Derivable G (fun y => y ∈ d.seedSupport) x :=
  ⟨d.support_valid, ⟨d.rebase (fun _ h => h)⟩⟩

theorem closure_closed (G : RuleGrammar U) (B : U → Prop) :
    RuleClosed G (Closure G B) := by
  classical
  intro r hr hp
  let ds : (i : Fin (G.inputs r).length) → Derivation G B ((G.inputs r).get i) :=
    fun i => Classical.choice ((closure_iff_derivable G B _).mp (hp i))
  exact (closure_iff_derivable G B _).mpr ⟨.rule r hr ds⟩

theorem RG_T1_least (G : RuleGrammar U) (B : U → Prop) {X : U → Prop}
    (hb : ∀ x, B x → X x) (hc : RuleClosed G X) :
    ∀ x, Closure G B x → X x := by
  intro x hx
  obtain ⟨d⟩ := (closure_iff_derivable G B x).mp hx
  exact d.sound hb hc

theorem closure_extensive (G : RuleGrammar U) (B : U → Prop) :
    ∀ x, B x → Closure G B x := fun _ h => ⟨0,h⟩

theorem closure_mono (G : RuleGrammar U) {B C : U → Prop}
    (h : ∀ x, B x → C x) : ∀ x, Closure G B x → Closure G C x :=
  RG_T1_least G B (fun x hx => closure_extensive G C x (h x hx)) (closure_closed G C)

theorem closure_idempotent (G : RuleGrammar U) (B : U → Prop) (x : U) :
    Closure G (Closure G B) x ↔ Closure G B x :=
  ⟨RG_T1_least G (Closure G B) (fun _ h => h) (closure_closed G B) x,
   closure_extensive G (Closure G B) x⟩

theorem closure_rules_mono {G H : RuleGrammar U}
    (f : G.Token → H.Token)
    (ha : ∀ r, G.allowed r → H.allowed (f r))
    (hp : ∀ r, H.inputs (f r) = G.inputs r)
    (ho : ∀ r, H.output (f r) = G.output r) (B : U → Prop) :
    ∀ x, Closure G B x → Closure H B x := by
  apply RG_T1_least G B (closure_extensive H B)
  intro r hr hs
  have hi : ∀ i : Fin (H.inputs (f r)).length,
      Closure H B ((H.inputs (f r)).get i) := (hp r).symm ▸ hs
  have h := closure_closed H B (f r) (ha r hr) hi
  exact ho r ▸ h

end ReceiptGeneration
