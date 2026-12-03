import C2.Runtime
import Mathlib.Tactic

/-! Logical bounded service for the already frozen coordinator. No safe-set or
funding assumption is hidden in the rank. The operational bound is completion
OR fault; continuing successful service needs its independent live gates. -/
namespace C2.Scheduling
open C1 Execution

def index : C2.Phase → Nat
  | .fund=>0 | .encode=>1 | .forward=>2 | .plant=>3
  | .backward=>4 | .ack=>5 | .commit=>6

def successor : C2.Phase → C2.Phase
  | .fund=>.encode | .encode=>.forward | .forward=>.plant
  | .plant=>.backward | .backward=>.ack | .ack=>.commit | .commit=>.fund

def remaining (s : C2.Live) : Nat := 2*(7-index s.phase)-(if s.gap then 1 else 0)

theorem remaining_positive (s : C2.Live) : 0<remaining s := by
  cases hp:s.phase <;> cases hg:s.gap <;> simp [remaining,index,hp,hg]

theorem remaining_le_fourteen (s : C2.Live) : remaining s≤14 := by
  cases hp:s.phase <;> cases hg:s.gap <;> simp [remaining,index,hp,hg]

def Shape (s : C2.Live) (m : C2.Move) (r : C2.StepResult) : Prop :=
  match m with
  | .wait => s.gap=false ∧ r.next.phase=s.phase ∧ r.next.gap=true ∧ r.delta.completed=0
  | .serve => r.next.phase=successor s.phase ∧ r.next.gap=false ∧
      r.delta.completed=(if s.phase==.commit then 1 else 0)

set_option maxHeartbeats 4000000

/-- Classify actual preparation; all refusal branches retain a nonempty fault.
These are the concrete function equations, not a supplied progress certificate. -/
theorem preparation_call_shape (c : C2.Config) (s : C2.Live) (m : C2.Move)
    (p : C2.Prepared) (hs:s.fault.isSome=false) (h:C2.prepare c s m=.call p) :
    m=.serve ∧ p.phase=s.phase ∧ p.live.phase=s.phase ∧ p.live.gap=false ∧ p.cost.completed=0 := by
  unfold C2.prepare at h
  simp only [hs,Bool.false_eq_true,if_false] at h
  split at h
  · simp [C2.stop] at h
  · split at h
    · simp [C2.stop] at h
    · cases m <;> cases hp:s.phase <;>
        simp_all [C2.aged,C2.pay,C2.stop]
      all_goals repeat' (split at h <;> simp_all [C2.pay,C2.stop,C2.aged])
      all_goals by_cases hz : s.stocks.plant = 0 <;> try simp [hz] at h
      all_goals repeat' (split at h)
      all_goals cases h
      all_goals simp

theorem preparation_done_shape (c : C2.Config) (s : C2.Live) (m : C2.Move)
    (r : C2.StepResult) (hs:s.fault.isSome=false) (h:C2.prepare c s m=.done r)
    (hr:r.next.fault.isSome=false) : Shape s m r := by
  unfold C2.prepare at h
  simp only [hs,Bool.false_eq_true,if_false] at h
  split at h
  · simp [C2.stop] at h; subst r; simp at hr
  · split at h
    · simp [C2.stop] at h; subst r; simp at hr
    · cases m <;> cases hp:s.phase <;>
        simp_all [C2.aged,C2.pay,C2.stop,Shape,successor,C2.allowed,C2.schedulerView]
      all_goals repeat' (split at h <;> simp_all [C2.pay,C2.stop,Shape,successor,C2.aged])
      all_goals by_cases hz : s.stocks.plant = 0 <;> try simp [hz] at h
      all_goals repeat' (split at h)
      all_goals cases h
      all_goals simp_all [Shape,successor]

set_option maxHeartbeats 200000

 theorem finished_native_shape (p : C2.Prepared) (v : C2.Native.View)
    (hg:p.live.gap=false) (hc:p.cost.completed=0)
    (hr:(C2.finishNative p v).next.fault.isSome=false) :
    (C2.finishNative p v).next.phase=successor p.phase ∧
    (C2.finishNative p v).next.gap=false ∧ (C2.finishNative p v).delta.completed=0 ∧
    p.phase≠.commit ∧ p.phase≠.fund := by
  cases hu:v.used <;> cases hf:v.fault <;> cases ho:v.output <;> cases hp:p.phase <;>
    simp_all [C2.finishNative,successor]
  all_goals split_ifs at hr ⊢ <;> simp_all

 theorem C2_T2_actual_nonfault_shape (c : C2.Config) (s : C2.Live) (m : C2.Move)
    (tick : Nat) (provider : Provider) (hs:s.fault.isSome=false)
    (hr:(C2.stepAt c s m tick provider).next.fault.isSome=false) :
    Shape s m (C2.stepAt c s m tick provider) := by
  cases hp:C2.prepare c s m with
  | done r=>
      have hh:r.next.fault.isSome=false := by simpa [C2.stepAt,hp] using hr
      simpa [C2.stepAt,hp] using preparation_done_shape c s m r hs hp hh
  | call p=>
      obtain ⟨hm,hphase,hlive,hgap,hcount⟩:=preparation_call_shape c s m p hs hp
      subst m
      have hh:(C2.finishNative p (C2.Native.view
          (C2.Native.invoke c.native p.live (C2.nativePhase p.phase) p.input tick provider))).next.fault.isSome=false := by
        simpa [C2.stepAt,hp] using hr
      obtain ⟨hnext,hg,hc,hnc,hnf⟩:=finished_native_shape p _ hgap hcount hh
      simp only [Shape,C2.stepAt,hp]
      refine ⟨?_,hg,?_⟩
      · simpa [hphase] using hnext
      · simp [hc,←hphase,hnc]

 theorem quiet_drop (s : C2.Live) (m : C2.Move) (r : C2.StepResult)
    (h:Shape s m r) (hc:r.delta.completed=0) : remaining r.next+1≤remaining s := by
  cases m with
  | wait=>
      rcases h with ⟨hg,hp,hn,_⟩
      cases hs:s.phase <;> simp [remaining,index,hp,hg,hn,hs]
  | serve=>
      rcases h with ⟨hp,hg,hn⟩
      cases hs:s.phase <;> cases hx:s.gap <;>
        simp_all [remaining,index,successor]

/-- Actual nonfaulting, noncommitting microsteps. Native response and time are
explicit data of each constructor; this is not a desired-state transition. -/
inductive Unfinished (c : C2.Config) : C2.Live → List C2.Move → C2.Live → Prop where
  | nil (s) : Unfinished c s [] s
  | cons (s : C2.Live) (m : C2.Move) (tick : Nat) (provider : Provider)
      (ms : List C2.Move) (u : C2.Live)
      (before:s.fault.isSome=false)
      (after:(C2.stepAt c s m tick provider).next.fault.isSome=false)
      (noCommit:(C2.stepAt c s m tick provider).delta.completed=0)
      (tail:Unfinished c (C2.stepAt c s m tick provider).next ms u) :
      Unfinished c s (m::ms) u

 theorem C2_T2_countdown (c : C2.Config) {s u : C2.Live} {ms : List C2.Move}
    (h:Unfinished c s ms u) : ms.length+remaining u≤remaining s := by
  induction h with
  | nil=>simp
  | cons s m tick provider ms u hb ha hc ht ih=>
      have hd:=quiet_drop s m _ (C2_T2_actual_nonfault_shape c s m tick provider hb ha) hc
      simp only [List.length_cons]
      omega

 theorem C2_T2_no_fourteen_unfinished (c : C2.Config) {s u : C2.Live} {ms : List C2.Move}
    (h:Unfinished c s ms u) : ms.length<14 := by
  have h1:=C2_T2_countdown c h
  have h2:=remaining_positive u
  have h3:=remaining_le_fourteen s
  omega

 theorem C2_T2_no_two_waits (c : C2.Config) (s u : C2.Live)
    (h:Unfinished c s [.wait,.wait] u) : False := by
  cases h with
  | cons s m tick p ms u hb ha hc ht=>
      have a:=C2_T2_actual_nonfault_shape c s .wait tick p hb ha
      cases ht with
      | cons t m tick2 p2 ms2 u hb2 ha2 hc2 ht2=>
          have b:=C2_T2_actual_nonfault_shape c
            (C2.stepAt c s .wait tick p).next .wait tick2 p2 hb2 ha2
          simp only [Shape] at a b
          exact Bool.noConfusion (a.2.2.1.symm.trans b.1)

/-- Pure finite schedule controls. Their unbounded-wait alphabet is NOT the
unchanged bounded-gap runtime's admitted menu. -/
def servicePosition : Nat → Nat
  | 0=>1
  | n+1=>servicePosition n+n+3

theorem servicePosition_ge (n : Nat) : n<servicePosition n := by
  induction n with
  | zero=>decide
  | succ n ih=>simp only [servicePosition]; omega

theorem servicePosition_strict (n : Nat) : servicePosition n<servicePosition (n+1) := by
  simp only [servicePosition]
  omega

theorem servicePosition_mono : StrictMono servicePosition := by
  exact strictMono_nat_of_lt_succ servicePosition_strict

def FairService (t : Nat) : Prop := ∃ n,servicePosition n=t

theorem C2_T2_fair_services_continue (T : Nat) : ∃ t, T≤t ∧ FairService t :=
  ⟨servicePosition T,Nat.le_of_lt (servicePosition_ge T),⟨T,rfl⟩⟩

theorem C2_T2_fair_gaps_unbounded (bound : Nat) :
    servicePosition (bound+1)-servicePosition bound>bound := by
  simp only [servicePosition]; omega

theorem C2_T2_no_service_between {n t : Nat}
    (lo:servicePosition n<t) (hi:t<servicePosition (n+1)) : ¬ FairService t := by
  rintro ⟨k,rfl⟩
  by_cases hkn:k≤n
  · have h:=servicePosition_mono.monotone hkn; omega
  · have h:=servicePosition_mono.monotone (show n+1≤k by omega); omega

end C2.Scheduling
