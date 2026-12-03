import C1.Protocol.Refinement

/-! Fixed C2-delay-v1 finite interface. The generic mathematical dossier also
allows other finite memory sizes and caps. This executable Lean core uses J=1,
queue age<=4, quotas (13,1,1,1), and a two-row local policy, exactly as the
canonical Python instance. No viability property is a field of these objects. -/
namespace C2
open C1 C1.Execution

inductive Phase where
  | fund | encode | forward | plant | backward | ack | commit
  deriving DecidableEq, Repr, Fintype
inductive Move where | serve | wait
  deriving DecidableEq, Repr, Fintype
inductive NetFault where
  | missingFeedback | missingMessage | fullBuffer | wrongMessage | staleMessage
  | invalidSchedule | insolvent | creditOverflow | supplierAbsent | supplierDenied
  | invalidBoundary | missingSeed | seedFailed | initializationFailed | missingAck
  deriving DecidableEq, Repr, Fintype
inductive Stop where
  | network (f : NetFault)
  | native (f : C1.Protocol.Failure)
  deriving DecidableEq, Repr, Fintype

/-- Ordered no-repeat use of the two actually registered keys. -/
inductive Used where | empty | noise | plant | noisePlant | plantNoise
  deriving DecidableEq, Repr, Fintype
 def Used.keys : Used → List Key
  | .empty=>[]
  | .noise=>[C1.BridgeExamples.randomKey]
  | .plant=>[C1.Protocol.Refinement.plantKey]
  | .noisePlant=>[C1.BridgeExamples.randomKey,C1.Protocol.Refinement.plantKey]
  | .plantNoise=>[C1.Protocol.Refinement.plantKey,C1.BridgeExamples.randomKey]
 def Used.decode (xs : List Key) : Option Used :=
   if xs=[] then some .empty
   else if xs=[C1.BridgeExamples.randomKey] then some .noise
   else if xs=[C1.Protocol.Refinement.plantKey] then some .plant
   else if xs=[C1.BridgeExamples.randomKey,C1.Protocol.Refinement.plantKey] then some .noisePlant
   else if xs=[C1.Protocol.Refinement.plantKey,C1.BridgeExamples.randomKey] then some .plantNoise
   else none
 theorem C2_T1_used_roundtrip (u : Used) : Used.decode u.keys=some u := by cases u <;> decide
 theorem used_no_duplicates (u : Used) : u.keys.Nodup := by cases u <;> decide

structure Policy where
  rows : B2.Stored.V (Fin 2) 2
 def Policy.choose (p : Policy) (old : Fin 2) : Fin 2 × Nat := p.rows.probe old
 def complement : Policy := ⟨.cons 1 (.cons 0 .nil)⟩
 theorem C2_T1_local_policy (p : Policy) (x y : Fin 2) (h:x=y) : p.choose x=p.choose y := by rw [h]
 theorem complement_choice (x : Fin 2) : (complement.choose x).1.val=1-x.val := by fin_cases x <;> rfl
 theorem policy_probe_exact (p : Policy) (x : Fin 2) : (p.choose x).1=p.rows.get x := B2.Stored.V.probe_value _ _

structure ForwardSlot where
  delivered : Bool
  bit : Fin 2
  tag : Bool
  credit : Bool
  age : Fin 5
  deriving DecidableEq, Repr, Fintype
structure ReturnSlot where
  returned : Bool
  bit : Fin 2
  tag : Bool
  age : Fin 5
  deriving DecidableEq, Repr, Fintype
structure Stocks where
  controller : Fin 14
  forward : Fin 2
  plant : Fin 2
  backward : Fin 2
  deriving DecidableEq, Repr, Fintype
 def Stocks.total (b : Stocks) : Nat := b.controller.val+b.forward.val+b.plant.val+b.backward.val
 def Stocks.zero : Stocks := ⟨0,0,0,0⟩
 def Stocks.initial : Stocks := ⟨13,1,0,1⟩
 def Stocks.get (s : Stocks) : Fin 4 → Nat
  | ⟨0,_⟩=>s.controller.val | ⟨1,_⟩=>s.forward.val | ⟨2,_⟩=>s.plant.val | ⟨3,_⟩=>s.backward.val
 def Stocks.pay (s : Stocks) (i : Fin 4) : Option Stocks :=
  if h:s.get i>0 then
   if i=0 then some {s with controller:=⟨s.controller.val-1,by omega⟩}
   else if i=1 then some {s with forward:=0}
   else if i=2 then some {s with plant:=0}
   else some {s with backward:=0}
  else none
 theorem pay_defined (b : Stocks) (i : Fin 4) : (b.pay i).isSome=true ↔ 0<b.get i := by
   by_cases h : 0 < b.get i
   · by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
       simp [Stocks.pay, h, h0, h1, h2]
   · simp [Stocks.pay, h]
 theorem pay_counts (b d : Stocks) (i : Fin 4) (h:b.pay i=some d) : d.total+1=b.total := by
   fin_cases i <;> cases b with
   | mk c f p r =>
     simp [Stocks.pay,Stocks.get] at h
     rcases h with ⟨hpos, rfl⟩
     simp [Stocks.total]
     omega

structure Live where
  controller : Option (Fin 8)
  plant : Option (Fin 4)
  forward : Option (Fin 1)
  backward : Option (Fin 1)
  last : Option (Fin 2)
  requested : Option (Fin 2) := none
  pending : Option (Fin 2) := none
  tag : Bool := false
  phase : Phase := .fund
  gap : Bool := false
  outgoing : Option ForwardSlot := none
  incoming : Option ReturnSlot := none
  used : Used := .empty
  stocks : Stocks := Stocks.zero
  fault : Option Stop := none
  deriving DecidableEq, Repr

 instance : Finite Live := by
   let encode : Live →
       Option (Fin 8) × Option (Fin 4) × Option (Fin 1) × Option (Fin 1) ×
       Option (Fin 2) × Option (Fin 2) × Option (Fin 2) × Bool × Phase × Bool ×
       Option ForwardSlot × Option ReturnSlot × Used × Stocks × Option Stop :=
     fun s => (s.controller, s.plant, s.forward, s.backward, s.last, s.requested,
       s.pending, s.tag, s.phase, s.gap, s.outgoing, s.incoming, s.used, s.stocks, s.fault)
   exact Finite.of_injective encode (by
     intro a b h
     cases a
     cases b
     simp_all [encode])

 noncomputable instance : Fintype Live := Fintype.ofFinite Live

structure ScheduleView where
  phase : Phase
  gap : Bool
  forwardFull : Bool
  backwardFull : Bool
  stopped : Bool
  deriving DecidableEq, Repr, Fintype
 def schedulerView (s : Live) : ScheduleView :=
   ⟨s.phase,s.gap,s.outgoing.isSome,s.incoming.isSome,s.fault.isSome⟩
 def allowed (v : ScheduleView) (m : Move) : Bool :=
   !v.stopped && (m==Move.serve || !v.gap)
 theorem C2_T1_scheduler_information (s t : Live) (m : Move)
    (h:schedulerView s=schedulerView t) : allowed (schedulerView s) m=allowed (schedulerView t) m := by rw [h]
 theorem at_bound_only_service (v : ScheduleView) (h:v.gap=true) : allowed v .wait=false := by simp [allowed,h]

/-- The canonical scheduler program inspects only the public gap. -/
 def scheduledMove (v : ScheduleView) : Move := if v.gap then .serve else .wait
 theorem C2_T1_scheduled_move_allowed (v : ScheduleView) (h:v.stopped=false) :
    allowed v (scheduledMove v)=true := by
   cases hg:v.gap <;> simp [scheduledMove,allowed,h,hg]
 theorem C2_T1_scheduled_move_public (s t : Live) (h:schedulerView s=schedulerView t) :
    scheduledMove (schedulerView s)=scheduledMove (schedulerView t) := by rw [h]

 def stale (s : Live) : Bool :=
   (s.outgoing.any (fun b=>b.age.val==4)) || (s.incoming.any (fun b=>b.age.val==4))
 def aged (s : Live) : Live :=
   {s with outgoing:=s.outgoing.map (fun b=>{b with age:=⟨min 4 (b.age.val+1),by omega⟩}),
           incoming:=s.incoming.map (fun b=>{b with age:=⟨min 4 (b.age.val+1),by omega⟩})}
 theorem C2_T1_age_exact (a : Fin 5) (h:a.val<4) : min 4 (a.val+1)=a.val+1 := by omega
 theorem aged_does_not_read_future (s : Live) : (aged s).last=s.last ∧ (aged s).pending=s.pending := ⟨rfl,rfl⟩

/-- Complete finite enumeration, not just the observed reachable sample. -/
 noncomputable def allLive : List Live := (Finset.univ : Finset Live).toList
 theorem C2_T1_finite_coverage (s : Live) : s∈allLive := by simp [allLive]
 theorem C2_T1_finite_nodup : allLive.Nodup := Finset.nodup_toList _

end C2
