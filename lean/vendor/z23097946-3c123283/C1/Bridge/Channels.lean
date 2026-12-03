import C1.Bridge.Span

namespace C1.Channels
open C1 Mediation LadderCompose
open scoped BigOperators

/-- Faults are absorbing data, not an omitted subprobability. -/
structure Channel (A B : Type) [Fintype A] [Fintype B] [DecidableEq B] where
  kernel : StochasticKernel (BridgeFault ⊕ A) (BridgeFault ⊕ B)
  absorbing : ∀ f y, kernel (.inl f) y = if y=.inl f then 1 else 0

 theorem stochastic_ext {A B : Type} [Fintype B] (K L:StochasticKernel A B)
    (h:∀ a b,K a b=L a b) : K=L := by
  cases K with
  | mk kv kn km =>
    cases L with
    | mk lv ln lm =>
      have he:kv=lv := funext (fun a=>funext (fun b=>h a b))
      cases he
      rfl

 theorem channel_ext {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (K L:Channel A B)
    (h:∀ a b,K.kernel a b=L.kernel a b) : K=L := by
  have he:=stochastic_ext K.kernel L.kernel h
  cases K; cases L
  simp_all

 def lift {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (K:StochasticKernel A (BridgeFault ⊕ B)) : Channel A B where
  kernel := {
    val := fun x=>match x with | .inl f=>fun y=>if y=.inl f then 1 else 0 | .inr a=>K a
    nonnegative := by
      intro x y
      cases x with
      | inl f => by_cases h : y = .inl f <;> simp [h]
      | inr a => exact K.nonnegative a y
    row_mass_one := by intro x; cases x with
      | inl f => simp [rowMass]
      | inr a => exact K.row_mass_one a }
  absorbing := by intro f y; rfl

 def identity (A : Type) [Fintype A] [DecidableEq A] : Channel A A where
  kernel := StochasticKernel.identity
  absorbing := by intro f y; rfl

 def comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (K:Channel A B) (L:Channel B C) : Channel A C where
  kernel := StochasticKernel.comp K.kernel L.kernel
  absorbing := by
    intro f y
    simp [StochasticKernel.comp,kernelComp,K.absorbing,L.absorbing]

 theorem C1_T2_serial_equation {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (K:Channel A B) (L:Channel B C)
    (a:BridgeFault⊕A) (c:BridgeFault⊕C) :
    (comp K L).kernel a c=∑ b,K.kernel a b*L.kernel b c := rfl

 theorem C1_T2_identity_left {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (K:Channel A B) : comp (identity A) K=K := by
  apply channel_ext
  intro a b
  simp [comp,identity,StochasticKernel.comp,StochasticKernel.identity,kernelComp,identityKernel]

 theorem C1_T2_identity_right {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq B] (K:Channel A B) : comp K (identity B)=K := by
  apply channel_ext
  intro a b
  simp [comp,identity,StochasticKernel.comp,StochasticKernel.identity,kernelComp,identityKernel]

 theorem C1_T2_serial_assoc {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (K:Channel A B) (L:Channel B C) (M:Channel C D) :
    comp (comp K L) M=comp K (comp L M) := by
  apply channel_ext
  intro a d
  exact congrFun (congrFun (kernelComp_assoc K.kernel.val L.kernel.val M.kernel.val) a) d

 theorem C1_T2_failure_absorbed {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (K:Channel A B) (L:Channel B C) (f:BridgeFault)
    (y:BridgeFault⊕C) : (comp K L).kernel (.inl f) y=if y=.inl f then 1 else 0 :=
  (comp K L).absorbing f y

 def targetLoss {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (K:Channel A B) (target:A→B) (a:A) : Rat :=
  ∑ y:BridgeFault⊕B, if y≠.inr (target a) then K.kernel (.inr a) y else 0

 theorem C1_T2_loss_complement {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (K:Channel A B) (target:A→B) (a:A) :
    targetLoss K target a=1-K.kernel (.inr a) (.inr (target a)) := by
  have h:=K.kernel.row_mass_one (.inr a)
  have split:(∑ y:BridgeFault⊕B, K.kernel (.inr a) y)=
    K.kernel (.inr a) (.inr (target a)) + targetLoss K target a := by
    calc
      (∑ y:BridgeFault⊕B, K.kernel (.inr a) y) =
          ∑ y:BridgeFault⊕B, ((if y=.inr (target a) then K.kernel (.inr a) y else 0) +
            (if y≠.inr (target a) then K.kernel (.inr a) y else 0)) := by
              apply Finset.sum_congr rfl
              intro y _
              by_cases hy:y=.inr (target a) <;> simp [hy]
      _ = K.kernel (.inr a) (.inr (target a)) + targetLoss K target a := by
        rw [Finset.sum_add_distrib]
        simp [targetLoss]
  unfold rowMass at h
  linarith
end C1.Channels
