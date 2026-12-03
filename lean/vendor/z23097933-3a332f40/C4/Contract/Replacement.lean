import C4.Package.Types
namespace C4.Contract

structure Spec (X Y : Type) where
  assume : X → Prop
  guarantee : X → Y → Prop

/-- No admitted promise is discharged by an empty behavior relation. -/
def Realizes {X Y : Type} (r : X → Y → Prop) (c : Spec X Y) : Prop :=
  ∀ x,c.assume x → (∃ y,r x y) ∧ (∀ y,r x y → c.guarantee x y)

structure Replacement {X0 X1 Y0 Y1 : Type}
    (old : Spec X0 Y0) (new : Spec X1 Y1)
    (r0 : X0 → Y0 → Prop) (r1 : X1 → Y1 → Prop)
    (input : X0 → X1) (relate : Y0 → Y1 → Prop) : Prop where
  accept : ∀ x,old.assume x → new.assume (input x)
  backward : ∀ x,old.assume x → ∀ y,r1 (input x) y → ∃ z,r0 x z ∧ relate z y

/-- Correct direction: every new possible result, not one favorable branch. -/
theorem C4_T2_contract_preservation {X0 X1 Y0 Y1 : Type}
    (old : Spec X0 Y0) (new : Spec X1 Y1)
    (r0 : X0 → Y0 → Prop) (r1 : X1 → Y1 → Prop)
    (input : X0 → X1) (relate : Y0 → Y1 → Prop)
    (replacement : Replacement old new r0 r1 input relate)
    (validOld : Realizes r0 old)
    (realNew : ∀ y,new.assume y → ∃ z,r1 y z)
    (target : X0 → Y1 → Prop)
    (implication : ∀ x z y,old.guarantee x z → relate z y → target x y) :
    ∀ x,old.assume x → (∃ y,r1 (input x) y) ∧ (∀ y,r1 (input x) y → target x y) := by
  intro x hx
  refine ⟨realNew _ (replacement.accept x hx),?_⟩
  intro y hy
  obtain ⟨z,hz,hr⟩:=replacement.backward x hx y hy
  exact implication x z y ((validOld x hx).2 z hz) hr

theorem C4_T2_replacement_comp {X0 X1 X2 Y0 Y1 Y2 : Type}
    (c0 : Spec X0 Y0) (c1 : Spec X1 Y1) (c2 : Spec X2 Y2)
    (r0 : X0 → Y0 → Prop) (r1 : X1 → Y1 → Prop) (r2 : X2 → Y2 → Prop)
    (u : X0 → X1) (v : X1 → X2) (R : Y0 → Y1 → Prop) (T : Y1 → Y2 → Prop)
    (h01 : Replacement c0 c1 r0 r1 u R) (h12 : Replacement c1 c2 r1 r2 v T) :
    Replacement c0 c2 r0 r2 (v ∘ u) (fun y z => ∃ m,R y m ∧ T m z) where
  accept:=fun x hx=>h12.accept _ (h01.accept x hx)
  backward:=by
    intro x hx z hz
    obtain ⟨m,hm,ht⟩:=h12.backward (u x) (h01.accept x hx) z hz
    obtain ⟨y,hy,hr⟩:=h01.backward x hx m hm
    exact ⟨y,hy,m,hr,ht⟩

/-- A reflected state maps every new protected step to an old protected step.
Only the stated guard is lifted; this grants no private-state policy access. -/
inductive Run {S A O : Type} (step : S → A → S → O → Prop) : S → List A → S → List O → Prop
 | nil (s) : Run step s [] s []
 | cons {s t u a as' o os} : step s a t o → Run step t as' u os → Run step s (a::as') u (o::os)

theorem C4_T2_finite_word {S T A O P : Type}
    (old : S → A → S → O → Prop) (new : T → A → T → P → Prop)
    (read : T → S) (observe : P → O)
    (localStep : ∀ t a u p,new t a u p → old (read t) a (read u) (observe p))
    {t u : T} {word : List A} {outputs : List P} (run : Run new t word u outputs) :
    Run old (read t) word (read u) (outputs.map observe) := by
  induction run with
  | nil s => exact .nil (read s)
  | cons h rest ih => exact .cons (localStep _ _ _ _ h) ih

theorem C4_T2_initialized_word {S T A O P : Type}
    (old : S → A → S → O → Prop) (new : T → A → T → P → Prop)
    (read : T → S) (observe : P → O) (I : S → Prop) (J : T → Prop)
    (initial : ∀ t,J t → I (read t))
    (localStep : ∀ t a u p,new t a u p → old (read t) a (read u) (observe p))
    {t u : T} {word : List A} {outputs : List P} (hj : J t) (h : Run new t word u outputs) :
    I (read t) ∧ Run old (read t) word (read u) (outputs.map observe) :=
  ⟨initial t hj,C4_T2_finite_word old new read observe localStep h⟩

theorem C4_T2_run_append {S A O : Type} (step : S → A → S → O → Prop)
    {s t u : S} {xs ys : List A} {os ps : List O}
    (a : Run step s xs t os) (b : Run step t ys u ps) : Run step s (xs++ys) u (os++ps) := by
  induction a generalizing u ys ps with
  | nil _ => exact b
  | cons h rest ih => exact .cons h (ih b)


/-- The relational version keeps a witness at every intermediate state. -/
theorem C4_T2_relational_word {S T A O P : Type}
    (old : S → A → S → O → Prop) (new : T → A → T → P → Prop)
    (R : S → T → Prop) (E : O → P → Prop)
    (localStep : ∀ s t a u p,R s t → new t a u p →
      ∃ v o,old s a v o ∧ R v u ∧ E o p)
    {t u : T} {word : List A} {outputs : List P}
    (run : Run new t word u outputs) {s : S} (start : R s t) :
    ∃ v os,Run old s word v os ∧ R v u ∧ List.Forall₂ E os outputs := by
  induction run generalizing s with
  | nil t => exact ⟨s,[],.nil s,start,.nil⟩
  | @cons t t' u a word p ps step tail ih =>
    obtain ⟨s',o,hs,hr,he⟩:=localStep s t a t' p start step
    obtain ⟨v,os,hrest,hend,hobs⟩:=ih hr
    exact ⟨v,o::os,.cons hs hrest,hend,.cons he hobs⟩

end C4.Contract

namespace C4.Contract

/-- Additional per-step work is not free. The bound accumulates along the
actual matched word, rather than being paid once for an arbitrarily long run. -/
theorem C4_T2_accumulated_work {O P : Type} (oldWork : O → Nat) (newWork : P → Nat)
    (extra : Nat) {os : List O} {ps : List P}
    (h : List.Forall₂ (fun o p => newWork p ≤ oldWork o + extra) os ps) :
    (ps.map newWork).sum ≤ (os.map oldWork).sum + os.length * extra := by
  induction h with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end C4.Contract
