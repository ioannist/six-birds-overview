import ReceiptGeneration.Probe.Blindness
import ReceiptGeneration.Roles.Semantics
import Mathlib

namespace ReceiptGeneration.Probe
open ReceiptGeneration.Roles
universe u v w

def PostSem {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) : Prop :=
  ∃ f : Reached q → Y, ∀ x, f (reachedMap q x) = m x

def FiberConstant {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) : Prop :=
  ∀ x x', q x = q x' → m x = m x'

theorem fiberConstant_iff_post {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) : FiberConstant q m ↔ PostSem q m := by
  constructor
  · intro h
    exact ⟨reachedFactor q m, reachedFactor_correct q m h⟩
  · rintro ⟨f,hf⟩ x y h
    calc
      m x = f (reachedMap q x) := (hf x).symm
      _ = f (reachedMap q y) := congrArg f (Subtype.ext h)
      _ = m y := hf y

theorem RG_T5_split {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) :
    ¬ PostSem q m ↔ ∃ x y, q x = q y ∧ m x ≠ m y := by
  classical
  constructor
  · intro h
    by_contra noSplit
    apply h
    apply (fiberConstant_iff_post q m).mp
    intro x y he
    by_contra ne
    exact noSplit ⟨x,y,he,ne⟩
  · rintro ⟨x,y,he,ne⟩ hp
    exact ne ((fiberConstant_iff_post q m).mpr hp x y he)

theorem post_unique {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) (f g : Reached q → Y)
    (hf : ∀ x, f (reachedMap q x) = m x)
    (hg : ∀ x, g (reachedMap q x) = m x) : f = g :=
  reachedFactor_unique q f g (fun x => (hf x).trans (hg x).symm)

/-- Distinct language- and budget-relative predicates; no converse from a
restricted language failure to a semantic split is asserted. -/
def PostLanguage {X Q Y C : Type} (q : X → Q) (m : X → Y)
    (allowed : C → Prop) (den : C → Reached q → Y) : Prop :=
  ∃ p, allowed p ∧ ∀ x, den p (reachedMap q x) = m x

def PostBudget {X Q Y C : Type} (q : X → Q) (m : X → Y)
    (allowed : C → Prop) (den : C → Reached q → Y)
    (cost : C → Nat) (b : Nat) : Prop :=
  ∃ p, allowed p ∧ cost p ≤ b ∧ ∀ x, den p (reachedMap q x) = m x

theorem language_implies_sem {X Q Y C : Type} {q : X → Q} {m : X → Y}
    {allowed : C → Prop} {den : C → Reached q → Y}
    (h : PostLanguage q m allowed den) : PostSem q m := by
  obtain ⟨p,_,hp⟩ := h
  exact ⟨den p,hp⟩

theorem budget_monotone {X Q Y C : Type} {q : X → Q} {m : X → Y}
    {allowed : C → Prop} {den : C → Reached q → Y} {cost : C → Nat}
    {a b : Nat} (hab : a ≤ b) (h : PostBudget q m allowed den cost a) :
    PostBudget q m allowed den cost b := by
  obtain ⟨p,ha,hc,hp⟩ := h
  exact ⟨p,ha,Nat.le_trans hc hab,hp⟩

theorem old_build_post {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) (noY : E.ySource = none) : PostSem publicValue (denote p) := by
  apply (fiberConstant_iff_post _ _).mp
  intro x y h
  apply RG_T6_blind d x y
  exact ⟨h,by simp [noY]⟩

/-- Pairing observations uses the actual reached image. -/
def joint {X : Type u} {Q : Type v} {Y : Type w} (q : X → Q) (m : X → Y) :=
  fun x => (q x,m x)

theorem joint_carries {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (m : X → Y) :
    PostSem (joint q m) q ∧ PostSem (joint q m) m :=
  ⟨⟨fun z => z.val.1,fun _ => rfl⟩,⟨fun z => z.val.2,fun _ => rfl⟩⟩

noncomputable def refinementMap {X : Type u} {Q : Type v} {Y : Type w}
    {R : Type} (r : X → R) (q : X → Q) (m : X → Y) :
    Reached r → Reached (joint q m) :=
  fun y => reachedMap (joint q m) (Classical.choose y.property)

theorem RG_T5_refinement {X : Type u} {Q : Type v} {Y : Type w} {R : Type}
    (r : X → R) (q : X → Q) (m : X → Y)
    (hq : PostSem r q) (hm : PostSem r m) :
    ∃! c : Reached r → Reached (joint q m),
      ∀ x, c (reachedMap r x) = reachedMap (joint q m) x := by
  let c := refinementMap r q m
  have hc : ∀ x, c (reachedMap r x) = reachedMap (joint q m) x := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (fiberConstant_iff_post r q).mpr hq _ x
        (Classical.choose_spec (reachedMap r x).property)
    · exact (fiberConstant_iff_post r m).mpr hm _ x
        (Classical.choose_spec (reachedMap r x).property)
  refine ⟨c,hc,?_⟩
  intro d hd
  exact reachedFactor_unique r d c (fun x => (hd x).trans (hc x).symm)

theorem diagonal_not_cartesian :
    ¬ ∃ z : Input, joint publicValue publicValue z = (false,true) := by
  rintro ⟨z,h⟩
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have e : false = true := h0.symm.trans h1
  cases e

theorem hidden_strict : ¬ PostSem publicValue (fun z : Input => z.y) := by
  apply (RG_T5_split _ _).mpr
  exact ⟨⟨false,false,false⟩,⟨false,true,false⟩,rfl,by decide⟩

theorem RG_T6_extension :
    Nonempty (Build acquiredEnvironment Code.sensorY) ∧
    ¬ PostSem publicValue (denote Code.sensorY) :=
  ⟨⟨.sensorY rfl⟩,hidden_strict⟩

theorem old_embeds {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build oldEnvironment p) : Nonempty (Build E p) := by
  induction d with
  | lit b => exact ⟨.lit b⟩
  | «public» => exact ⟨.«public»⟩
  | sensorY h => cases h
  | publicCopy h => cases h
  | neg dp ih => exact ⟨.neg (Classical.choice ih)⟩
  | conj dp dq ihp ihq => exact ⟨.conj (Classical.choice ihp) (Classical.choice ihq)⟩
  | pair dp dq ihp ihq => exact ⟨.pair (Classical.choice ihp) (Classical.choice ihq)⟩
  | fst dp ih => exact ⟨.fst (Classical.choice ih)⟩
  | snd dp ih => exact ⟨.snd (Classical.choice ih)⟩

end ReceiptGeneration.Probe
