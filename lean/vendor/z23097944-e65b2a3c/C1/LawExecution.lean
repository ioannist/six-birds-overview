import C1.Execution

namespace C1.Execution
open C1 Weighted
open scoped BigOperators

/-- These are local gate premises, not an assumed evaluator/guarantee equation. -/
structure TicketReady (ctx : Context) (key : Key) (tick : Nat) (used : List Key) where
  source : Source
  visits : Nat
  found : resolve key ctx.sources=(some source,visits)
  permitted : source.permitted=true
  installed : source.installed=true
  released : source.release≤tick
  fresh : source.once=false ∨ key∉used

 theorem invoked_ticket (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key)
    (ready : TicketReady ctx key tick used)
    (t : Fin (total (T.row x u).cells)) :
    (invoke T ctx key x u tick used (fun _ _ => some t.val)).value =
      (select (T.row x u).cells t.val).getD (.inl .invalidTicket) := by
  by_cases hd : total (T.row x u).cells=1
  · have ht : t.val=0 := by have h:=t.isLt; omega
    simpa [ht] using (invoke_unit T ctx key x u tick used (fun _ _=>some t.val) hd).2.2
  · have hg:=gate_success ctx key tick used (total (T.row x u).cells)
      (fun _ _=>some t.val) ready.source ready.visits t.val ready.found
      ready.permitted ready.installed ready.released ready.fresh rfl t.isLt
    exact invoke_sampled T ctx key x u tick used _ t.val hd hg.1 hg.2.1

 theorem option_default_eq_iff {α : Type} (r : Option α) (d y : α)
    (h : ∃ z,r=some z) : r.getD d=y ↔ r=some y := by
  rcases h with ⟨z,rfl⟩
  simp

/-- Exact histogram of the ACTUAL admitted invocation under the stipulated
uniform finite ticket law. The provider law itself is an external premise. -/
 theorem C1_T1_invocation_law (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key)
    (ready : TicketReady ctx key tick used)
    (ha : ctx.active=true) (he : ctx.executionPermitted=true) (y : Value n o) :
    ((∑ t : Fin (total (T.row x u).cells),
      if (admittedInvoke T ctx key x u tick used (fun _ _=>some t.val)).value=y
      then 1 else 0 : Nat) : Rat) / total (T.row x u).cells = T.kernel (x,u) y := by
  have hsum : (∑ t : Fin (total (T.row x u).cells),
      if (admittedInvoke T ctx key x u tick used (fun _ _=>some t.val)).value=y then 1 else 0 : Nat) =
      ∑ t : Fin (total (T.row x u).cells), if select (T.row x u).cells t.val=some y then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    rw [active_local ctx ha he,invoked_ticket T ctx key x u tick used ready t]
    have hi := option_default_eq_iff (select (T.row x u).cells t.val)
      (.inl .invalidTicket) y ((T.row x u).no_out_of_range_leaf t)
    by_cases hp : (select (T.row x u).cells t.val).getD (.inl .invalidTicket) = y
    · have hs := hi.mp hp
      simp [hp, hs]
    · have hs : select (T.row x u).cells t.val ≠ some y := fun hs => hp (hi.mpr hs)
      simp [hp, hs]
  rw [hsum]
  exact (T.row x u).C1_T1_exact_law y

/-- A recorded support-wise contract is preserved by the actual ticket routine
provided the probability premise is applied to this same kernel and context. -/
 theorem table_nonempty_sample (T : Table n i o) (x : Fin n) (u : Fin i)
    (t : Fin (total (T.row x u).cells)) : ∃ y,(T.eval x u t.val).1=some y := by
  rw [C1_T1_table_value]
  exact (T.row x u).no_out_of_range_leaf t

/-- Full fault-inclusive law for any finite, explicitly supplied response law.
The deterministic map is the ACTUAL admitted invocation; a missing reply is not
removed. This is local random-source interpretation, not horizontal wiring. -/
def responseKernel {R : Type} [Fintype R] (law : LadderCompose.StochasticKernel Unit R)
    (decode : R → Option Nat) (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) :
    LadderCompose.StochasticKernel Unit (Value n o) :=
  LadderCompose.StochasticKernel.comp law
    (Weighted.Row.kernel (fun r => Weighted.Row.point
      (admittedInvoke T ctx key x u tick used (fun _ _=>decode r)).value))

 theorem C1_T1_full_response_normalized {R : Type} [Fintype R]
    (law : LadderCompose.StochasticKernel Unit R) (decode : R → Option Nat)
    (T : Table n i o) (ctx : Context) (key : Key) (x : Fin n) (u : Fin i)
    (tick : Nat) (used : List Key) :
    LadderCompose.rowMass (responseKernel law decode T ctx key x u tick used ())=1 :=
  (responseKernel law decode T ctx key x u tick used).row_mass_one ()

 theorem C1_T1_response_equation {R : Type} [Fintype R]
    (law : LadderCompose.StochasticKernel Unit R) (decode : R → Option Nat)
    (T : Table n i o) (ctx : Context) (key : Key) (x : Fin n) (u : Fin i)
    (tick : Nat) (used : List Key) (y : Value n o) :
    responseKernel law decode T ctx key x u tick used () y =
      ∑ r, law () r * (if y=(admittedInvoke T ctx key x u tick used (fun _ _=>decode r)).value
        then 1 else 0) := by
  simp [responseKernel,LadderCompose.StochasticKernel.comp,LadderCompose.kernelComp,
    Weighted.Row.kernel,Weighted.Row.point_law]

end C1.Execution
