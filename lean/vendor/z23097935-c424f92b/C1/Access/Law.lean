import C1.Access.Initialized
import C1.Bridge.Channels

namespace C1.Access
open C1 Execution Mediation LadderCompose
open scoped BigOperators

/-- Push an explicitly supplied finite world law through an actual observable.
A possible selected outcome is not a proof of this law's source premises. -/
def push {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (μ:StochasticKernel Unit Ω) (f:Ω→Y) : StochasticKernel Unit Y :=
  StochasticKernel.comp μ (Weighted.Row.kernel (fun w=>Weighted.Row.point (f w)))

 theorem push_equation {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (μ:StochasticKernel Unit Ω) (f:Ω→Y) (y:Y) :
    push μ f () y=∑ w, μ () w * (if y=f w then 1 else 0) := by
  simp [push,StochasticKernel.comp,kernelComp,Weighted.Row.kernel,Weighted.Row.point_law]

 theorem C1_T3_law_pointwise {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (μ:StochasticKernel Unit Ω) (f g:Ω→Y) (h:∀ w,f w=g w) : push μ f=push μ g := by
  have he:f=g:=funext h
  rw [he]

/-- The visible-ticket marginal, not arbitrary hidden marginal or source names,
is the condition used to compare observable execution distributions. -/
def MarginalEq {V H : Type} [Fintype V] [Fintype H]
    (μ ν:StochasticKernel Unit (V×H)) : Prop :=
  ∀ v, (∑ h, μ () (v,h))=∑ h,ν () (v,h)

 theorem C1_T3_visible_marginal {V H Y : Type} [Fintype V] [Fintype H] [Fintype Y]
    [DecidableEq Y] (μ ν:StochasticKernel Unit (V×H)) (f:V×H→Y) (g:V→Y)
    (factor:∀ v h,f (v,h)=g v) (hm:MarginalEq μ ν) : push μ f=push ν f := by
  apply C1.Channels.stochastic_ext
  intro u y
  cases u
  rw [push_equation,push_equation]
  simp only [Fintype.sum_prod_type,factor]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hy : y = g v <;> simp [hy, hm v]

/-- Replay constructs the factor for the reached observable of actual programs.
The providers indexed by h agree only on declared released information. -/
 theorem C1_T3_program_factor {V H Y α : Type} (h0:H) (ctx:Context) (allow:List Key)
    (tick:Nat) (used:List Key) (code:Program α) (providers:V→H→Provider)
    (observe:Result α→Y)
    (eq:∀ v h, ReleasedEq ctx allow tick (providers v h) (providers v h0)) :
    ∃ g:V→Y, ∀ v h, observe (eval ctx allow tick (providers v h) code used)=g v := by
  refine ⟨fun v=>observe (eval ctx allow tick (providers v h0) code used),?_⟩
  intro v h
  rw [C1_T3_eval_replay ctx allow tick _ _ (eq v h) tick (Nat.le_refl _) code used]
theorem C1_T3_conditional_law {V H Y : Type} [Fintype V] [Fintype Y]
    [DecidableEq Y] (h0:H) (μ:H→StochasticKernel Unit V) (f:V→H→Y)
    (hf:∀ v h,f v h=f v h0) (hm:∀ h,μ h=μ h0) (h:H) :
    push (μ h) (fun v=>f v h)=push (μ h0) (fun v=>f v h0) := by
  rw [hm h]
  exact C1_T3_law_pointwise _ _ _ (fun v=>hf v h)

end C1.Access
