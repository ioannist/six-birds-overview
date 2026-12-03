import C2.Resources.Transfers
import C2.Control.Laboratory

/-! Actual finite credits, local liquidity and conditional repeated service.
A renewable refill law is an explicit continuing environment assumption, not
an authenticated infinite bank. No global supply allowance is a new allocator. -/
namespace C2.Resources
open C1 Execution

def grant (s : Stocks) : Nat := (13-s.controller.val)+(1-s.forward.val)+(1-s.backward.val)

theorem C2_T4_grant_bound (s : Stocks) : grant s≤15 := by
  simp only [grant]; omega

theorem refill_total (s : Stocks) :
    (Stocks.mk 13 1 s.plant 1).total=s.total+grant s := by
  have hc:=s.controller.isLt
  have hf:=s.forward.isLt
  have hb:=s.backward.isLt
  simp only [Stocks.total,grant]; omega

theorem C2_T4_actual_funding (c : Config) (s : Live)
    (hf:s.phase=.fund) (live:s.fault=none)
    (empty:s.outgoing=none ∧ s.incoming=none ∧ s.pending=none)
    (refill:c.refill=true) (present:c.supplierPresent=true) (right:c.supplierPermitted=true) :
    ∃ r,prepare c s .serve=.done r ∧ r.delta.supplied=grant s.stocks ∧
       r.next.stocks.controller=12 ∧ r.next.stocks.forward=1 ∧
       r.next.stocks.plant=s.stocks.plant ∧ r.next.stocks.backward=1 := by
  rcases empty with ⟨ho,hi,hp⟩
  simp [prepare,hf,live,ho,hi,hp,refill,present,right,stale,aged,
    allowed,schedulerView,pay,Stocks.pay,Stocks.get,grant]
  omega

private def PaidPreparation : Preparation → Prop
  | .done r => r.next.fault.isSome = false → r.delta.spent = 1
  | .call p => p.cost.spent = 1

private theorem PaidPreparation.pay (base : Live) (i : Fin 4)
    (k : Live → Preparation)
    (h : ∀ b, base.stocks.pay i = some b →
      PaidPreparation (k {base with stocks := b})) :
    PaidPreparation (C2.pay base i k) := by
  unfold C2.pay
  split
  · simp [PaidPreparation, stop]
  · rename_i b hb
    exact h b hb

set_option maxHeartbeats 3000000 in
private theorem prepare_paid (c : Config) (s : Live) (m : Move)
    (hs : s.fault.isSome = false) : PaidPreparation (prepare c s m) := by
  change PaidPreparation (prepare c s m)
  unfold prepare
  split
  · simp_all
  · split
    · simp [PaidPreparation, stop]
    · split
      · simp [PaidPreparation, stop]
      · dsimp only
        cases m
        · cases hphase : s.phase <;> try simp only [hphase]
          all_goals repeat' (first | split | split_ifs)
          all_goals try apply PaidPreparation.pay
          all_goals simp_all [PaidPreparation, pay, stop, aged]
        · apply PaidPreparation.pay
          intro b hb
          simp [PaidPreparation]

private def SupplyFreePreparation : Preparation → Prop
  | .done r => r.delta.supplied = 0
  | .call p => p.cost.supplied = 0

private theorem SupplyFreePreparation.pay (base : Live) (i : Fin 4)
    (k : Live → Preparation)
    (h : ∀ b, base.stocks.pay i = some b →
      SupplyFreePreparation (k {base with stocks := b})) :
    SupplyFreePreparation (C2.pay base i k) := by
  unfold C2.pay
  split
  · simp [SupplyFreePreparation, stop]
  · rename_i b hb
    exact h b hb

set_option maxHeartbeats 3000000 in
private theorem prepare_supply_free (c : Config) (s : Live) (m : Move)
    (hc : c.refill = false) : SupplyFreePreparation (prepare c s m) := by
  change SupplyFreePreparation (prepare c s m)
  unfold prepare
  split
  · simp [SupplyFreePreparation]
  · split
    · simp [SupplyFreePreparation, stop]
    · split
      · simp [SupplyFreePreparation, stop]
      · dsimp only
        cases m
        · cases hphase : s.phase <;> try simp only [hphase, hc]
          all_goals repeat' (first | split | split_ifs)
          all_goals try apply SupplyFreePreparation.pay
          all_goals simp_all [SupplyFreePreparation, pay, stop, aged, hc]
        · apply SupplyFreePreparation.pay
          intro b hb
          simp [SupplyFreePreparation]

theorem C2_T4_actual_nonfault_payment (c : Config) (s : Live) (m : Move)
    (t : Nat) (provider : Provider) (hs:s.fault.isSome=false)
    (hr:(stepAt c s m t provider).next.fault.isSome=false) :
    (stepAt c s m t provider).delta.spent=1 := by
  have hprep := prepare_paid c s m hs
  unfold stepAt at hr ⊢
  cases hp:prepare c s m with
  | done r=>
    simp only [hp] at hr ⊢
    have h : r.next.fault.isSome = false → r.delta.spent = 1 := by
      simpa [hp, PaidPreparation] using hprep
    simpa [hp] using h hr
  | call p=>
    simp only [hp] at hr ⊢
    have hd:=native_keeps_debit p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider))
    have h : p.cost.spent = 1 := by simpa [hp, PaidPreparation] using hprep
    simpa [hp, hd.1] using h

theorem C2_T4_no_refill_step (c : Config) (s : Live) (m : Move)
    (t : Nat) (provider : Provider) (hc:c.refill=false) :
    (stepAt c s m t provider).delta.supplied=0 := by
  have hprep := prepare_supply_free c s m hc
  unfold stepAt
  cases hp:prepare c s m with
  | done r=>
    simp only [hp]
    have h : r.delta.supplied = 0 := by
      simpa [hp, SupplyFreePreparation] using hprep
    simpa [hp] using h
  | call p=>
    simp only [hp]
    have hd:=native_keeps_debit p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider))
    have h : p.cost.supplied = 0 := by
      simpa [hp, SupplyFreePreparation] using hprep
    simpa [hp, hd.2.1] using h

theorem C2_T4_no_refill_run (c : Config) (s : State) (is : List Input)
    (hc:c.refill=false) : supplySum (run c s is).2=0 := by
  induction is generalizing s with
  | nil=>simp [run,supplySum]
  | cons i is ih=>
    have hd:=C2_T4_no_refill_step c s.live i.move s.tick (fun k _=>i.answers k) hc
    have ht:=ih (advance c s i).1
    simp only [run,supply_append,ht,Nat.add_zero]
    unfold advance
    split <;> simp_all [supplySum]

/-- Inductive actual funded prefixes: selected providers remain explicit. -/
inductive PaidTrace (c : Config) : State → List Input → State → List Event → Prop where
 | nil (s) : PaidTrace c s [] s []
 | cons (s t u) (i) (is) (e) (es)
     (hs:s.live.fault.isSome=false)
     (head:advance c s i=(t,some e))
     (ht:t.live.fault.isSome=false)
     (tail:PaidTrace c t is u es) : PaidTrace c s (i::is) u (e::es)

theorem paid_recorded (c : Config) {s t is es} (h:PaidTrace c s is t es) : Recorded c s is t es := by
  induction h with
  | nil s=>exact .nil s
  | cons s t u i is e es hs head ht tail ih=>
    simpa using Recorded.step s t u i is (some e) es head ih

theorem C2_T4_paid_event_count (c : Config) {s t is es} (h:PaidTrace c s is t es) :
    spentSum es=es.length := by
  induction h with
  | nil=>rfl
  | cons s t u i is e es hs head ht tail ih=>
    have pair := head
    simp only [advance,hs,Bool.false_eq_true,if_false,Prod.mk.injEq,Option.some.injEq] at pair
    have he: e.result=stepAt c s.live i.move s.tick (fun k _=>i.answers k) :=
      congrArg Event.result pair.2.symm
    have hnext:(stepAt c s.live i.move s.tick (fun k _=>i.answers k)).next.fault.isSome=false := by
      have eq:=congrArg (fun z : State=>z.live.fault.isSome) pair.1
      exact eq.trans ht
    have hp:=C2_T4_actual_nonfault_payment c s.live i.move s.tick (fun k _=>i.answers k) hs hnext
    change e.result.delta.spent+spentSum es=(e::es).length
    rw [he,hp,ih]
    simp [Nat.add_comm]

theorem C2_T4_finite_reserve (c : Config) {s t is es}
    (h:PaidTrace c s is t es) (noSupply:supplySum es=0) :
    es.length≤stock s.live := by
  have hr:run c s is=(t,es):=(C2_T1_recorded_iff _ _ _ _ _).mp (paid_recorded c h)
  have hb:=C2_T4_telescope c s is
  rw [hr,noSupply,C2_T4_paid_event_count c h] at hb
  omega

theorem C2_T4_no_unlimited_finite_reserve (c : Config) (s : State)
    (H:∀ n,∃ t is es,PaidTrace c s is t es ∧ supplySum es=0 ∧ es.length=n) : False := by
  obtain ⟨t,is,es,ht,hs,hn⟩:=H (stock s.live+1)
  have bound:=C2_T4_finite_reserve c ht hs
  omega

/-- Combines the actual funded invariant with the actual countdown, without
constructing a physical forever-available supplier or assuming a safe self-loop. -/
theorem C2_T4_funded_next (p : Policy) (s : Live) (m : Move) (ticket : Fin 4)
    (h:Control.Laboratory.Funded p s) (hm:allowed (schedulerView s) m=true) :
    Control.Laboratory.Funded p (selected (Control.Laboratory.canonical p) s m
      (Control.Laboratory.answers ticket)) :=
  Control.Laboratory.C2_T3_funded_invariant_step p s m ticket h hm

theorem C2_T4_service_deadline (p : Policy) {s t : Live} {ms : List Move}
    (h:Scheduling.Unfinished (Control.Laboratory.canonical p) s ms t) : ms.length<14 :=
  Scheduling.C2_T2_no_fourteen_unfinished _ h

/-- Plenty of aggregate stock does not pay the empty due forward account. -/
theorem C2_T4_liquidity_not_total :
    (Stocks.mk 13 0 0 1).total=14 ∧ (Stocks.mk 13 0 0 1).pay 1=none := by decide

theorem C2_T4_credit_not_work :
    (Delta.mk 18 1 0 0 0 0).work ≠ (Delta.mk 18 1 0 0 0 0).spent := by decide

end C2.Resources
