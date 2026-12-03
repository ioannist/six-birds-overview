import C1.Bridge.Channels

namespace C1.Loss
/-- Classical reached factorization, with finite exhaustive witness controls.
P1/F34 own the principle; no runtime access condition is concluded from it. -/
def FiberConstant (q:X→Q) (f:X→Y) : Prop := ∀ x y,q x=q y→f x=f y
abbrev Reached (q:X→Q) := {v:Q // ∃ x,q x=v}

def reached (q:X→Q) (x:X) : Reached q := ⟨q x,⟨x,rfl⟩⟩

noncomputable def factor (q:X→Q) (f:X→Y) (v:Reached q) : Y :=
  f (Classical.choose v.property)

 theorem C1_T2_factor_equation (q:X→Q) (f:X→Y) (h:FiberConstant q f) (x:X) :
    factor q f (reached q x)=f x := by
  exact h _ x (Classical.choose_spec (reached q x).property)

 theorem C1_T2_factor_unique (q:X→Q) (f:X→Y) (g k:Reached q→Y)
    (hg:∀ x,g (reached q x)=f x) (hk:∀ x,k (reached q x)=f x) : g=k := by
  funext v
  rcases v.property with ⟨x,hx⟩
  have hv:reached q x=v:=Subtype.ext hx
  rw [← hv,hg,hk]

 theorem C1_T2_factor_iff (q:X→Q) (f:X→Y) :
    FiberConstant q f ↔ ∃ g:Reached q→Y,∀ x,g (reached q x)=f x := by
  constructor
  · intro h; exact ⟨factor q f,C1_T2_factor_equation q f h⟩
  · rintro ⟨g,hg⟩ x y hxy
    rw [← hg x,← hg y]
    congr 1
    exact Subtype.ext hxy

 theorem C1_T2_lossy_sufficient : ∀ x:Bool×Bool,(fun b:Bool=>b) x.1=x.1 := by
  intro x; rfl

 theorem C1_T2_hidden_not_recovered : ¬∃ d:Bool→Bool,∀ x:Bool×Bool,d x.1=x.2 := by
  rintro ⟨d,h⟩
  have a:=h (false,false)
  have b:=h (false,true)
  simp at a b
  rw [a] at b
  cases b
open scoped BigOperators

/-- Exact total-variation comparison with a deterministic intended target.
This is a small P4-compatible loss adapter, not a new metric programme. -/
def targetTV {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (K:C1.Channels.Channel A B) (target:A→B) (a:A) : Rat :=
  (∑ y:C1.Mediation.BridgeFault⊕B,
     |K.kernel (.inr a) y - (if y=.inr (target a) then 1 else 0)|)/2

 theorem C1_T2_tv_equals_target_loss {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (K:C1.Channels.Channel A B) (target:A→B) (a:A) :
    targetTV K target a=C1.Channels.targetLoss K target a := by
  let y0:C1.Mediation.BridgeFault⊕B:=.inr (target a)
  have hb:K.kernel (.inr a) y0≤1 := by
    calc
      K.kernel (.inr a) y0 ≤ ∑ y, K.kernel (.inr a) y :=
        Finset.single_le_sum (fun y _=>K.kernel.nonnegative _ y) (Finset.mem_univ y0)
      _ = 1 := K.kernel.row_mass_one (.inr a)
  have terms:∀ y:C1.Mediation.BridgeFault⊕B,
      |K.kernel (.inr a) y - (if y=y0 then 1 else 0)| =
      (if y=y0 then 1-K.kernel (.inr a) y0 else 0) +
      (if y≠y0 then K.kernel (.inr a) y else 0) := by
    intro y
    by_cases he:y=y0
    · subst y
      simp [abs_of_nonpos (sub_nonpos.mpr hb)]
    · simp [he,abs_of_nonneg (K.kernel.nonnegative (.inr a) y)]
  have hs:targetTV K target a=
      ((1-K.kernel (.inr a) y0)+C1.Channels.targetLoss K target a)/2 := by
    unfold targetTV
    change (∑ y, |K.kernel (.inr a) y-(if y=y0 then 1 else 0)|)/2=_
    simp_rw [terms]
    rw [Finset.sum_add_distrib]
    simp [C1.Channels.targetLoss,y0]
  rw [hs,C1.Channels.C1_T2_loss_complement]
  change ((1-K.kernel (.inr a) y0)+(1-K.kernel (.inr a) y0))/2=1-K.kernel (.inr a) y0
  ring
end C1.Loss
