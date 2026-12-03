import C1.Protocol.Runtime
import C1.Protocol.FiniteLaw

/-! Finite semantics of the five public stages. A packet retains the plant's
private mode and controller phase. The external target is NOT substituted into
the plant input. Faults carry their stage and keep their actual partial state. -/
namespace C1.Protocol.Model
open C1 Weighted Mediation Laboratory BridgeExamples
open scoped BigOperators

inductive Mode where
  | clean | noisy | erasing | wrong
  deriving DecidableEq, Repr, Fintype

 def rawWrong : RawTable 1 2 4 2 :=
  ⟨BridgeExamples.left,BridgeExamples.right,
   .cons (Row.point (0,.inr (bad 0))) (.cons (Row.point (0,.inr (bad 1))) .nil)⟩
 def wrong : Stored 1 2 4 2 := ⟨rawWrong,by decide,.ret 0,randomKey⟩
 def forward (m : Mode) : Stored 1 2 4 2 :=
  match m with | .clean=>clean | .noisy=>noisy | .erasing=>erased | .wrong=>wrong

structure Packet where
  controller : Fin 8
  plant : Fin 4
  message : Fin 2
  fault : Option Failure := none
  deriving DecidableEq, Repr, Fintype

 def source (c : Fin 8) (x : Fin 4) (r : Fin 2) : Packet := ⟨c,x,r,none⟩
 def observe (a : Packet) : Option (Fin 2) := if a.fault.isSome then none else some a.message
 def fail (ph : Phase) (f : BridgeFault) (a : Packet) : Packet := {a with fault:=some (ph,f)}

 def mapController (ack : Bool) (a : Packet) (v : Value 8 4) : Packet :=
  let ph:=if ack then Phase.ack else Phase.encode
  match v with
  | .inl f=>fail ph (.node f) a
  | .inr (s,o)=>
    let a':={a with controller:=s}
    match controllerPort ack v with
    | .error f=>fail ph f a'
    | .ok b=>{a' with message:=b}

 def mapPlant (a : Packet) (v : Value 4 2) : Packet :=
  match v with
  | .inl f=>fail .plant (.node f) a
  | .inr (s,o)=>{a with plant:=s,message:=o}

 def mapBridge (ph : Phase) (a : Packet) (v : Delivered (Fin 1) (Fin 2)) : Packet :=
  match v.2 with
  | .inl f=>fail ph f a
  | .inr b=>{a with message:=b}

/-- Maps actual stored semantic rows; guarantees are not stored in these rows. -/
 def row (mode : Mode) (ph : Phase) (a : Packet) : Row Packet :=
  if a.fault.isSome then Row.point a else
  match ph with
  | .encode=>mapRow (mapController false a) (controllerCode.row a.controller (taggedInput false a.message))
  | .forward=>mapRow (mapBridge .forward a) ((forward mode).selected.deliveredRow 0 a.message)
  | .plant=>mapRow (mapPlant a) (plantCode.row a.plant a.message)
  | .backward=>mapRow (mapBridge .backward a) (BridgeExamples.pass.selected.deliveredRow 0 a.message)
  | .ack=>mapRow (mapController true a) (controllerCode.row a.controller (taggedInput true a.message))

 def kernel (mode : Mode) (ph : Phase) := Row.kernel (row mode ph)

 theorem row_total_le_four : ∀ mode ph a, total (row mode ph a).cells ≤ 4 := by
  native_decide

 def choose (mode : Mode) (ph : Phase) (a : Packet) (t : Nat) : Packet :=
  if a.fault.isSome then a else
  (select (row mode ph a).cells t).getD (fail ph (.node .invalidTicket) a)

 theorem choose_stopped (mode : Mode) (ph : Phase) (a : Packet) (f : Failure)
    (h:a.fault=some f) (t : Nat) : choose mode ph a t=a := by simp [choose,h]

 theorem C1_T4_stage_histogram (mode : Mode) (ph : Phase) (a y : Packet) :
    ((∑ t : Fin (total (row mode ph a).cells),if choose mode ph a t.val=y then 1 else 0 : Nat):Rat)
     /total (row mode ph a).cells=kernel mode ph a y := by
  by_cases h:a.fault.isSome=true
  · have hr : row mode ph a = Row.point a := by simp [row, h]
    have hc : ∀ t, choose mode ph a t = a := by intro t; simp [choose, h]
    simp only [kernel]
    rw [hr]
    simp [hc, Row.kernel, Row.point_law, Row.point, total, eq_comm]
    rw [hr]
    simp [Row.point_law, eq_comm]
  · have hs:∀ t:Fin (total (row mode ph a).cells),
        (choose mode ph a t.val=y) ↔ select (row mode ph a).cells t.val=some y := by
      intro t
      simp only [choose,h,Bool.false_eq_true,if_false]
      exact Execution.option_default_eq_iff _ _ _ ((row mode ph a).no_out_of_range_leaf t)
    simp_rw [hs]
    exact (row mode ph a).C1_T1_exact_law y

 def chain (mode : Mode) : List Phase → LadderCompose.StochasticKernel Packet Packet
  | []=>LadderCompose.StochasticKernel.identity
  | ph::phs=>LadderCompose.StochasticKernel.comp (kernel mode ph) (chain mode phs)

 def roundKernel (mode : Mode) := chain mode stages

 theorem C1_T4_composed_normalized (mode : Mode) (a : Packet) :
    LadderCompose.rowMass (roundKernel mode a)=1 := (roundKernel mode).row_mass_one a

set_option maxRecDepth 4096 in
 theorem C1_T4_sequential_sum (mode : Mode) (ph : Phase) (ps : List Phase) (a b : Packet) :
    chain mode (ph::ps) a b=∑ c,kernel mode ph a c*chain mode ps c b := by
  change LadderCompose.kernelComp (kernel mode ph).val (chain mode ps).val a b = _
  rfl

/-- Finite tickets parametrize a complete represented round. Skipped tickets
have no operational query; their mathematical weights marginalize to one. -/
 def bridgeDenom : Mode → Nat | .clean=>1 | .noisy=>4 | .erasing=>2 | .wrong=>1
 theorem bridgeDenom_positive (m : Mode) : 0<bridgeDenom m := by cases m <;> decide

 def selectedRound (mode : Mode) (a : Packet) (b : Fin (bridgeDenom mode)) (t : Fin 4) : Packet :=
  let e:=choose mode .encode a 0
  let f:=choose mode .forward e b.val
  let p:=choose mode .plant f t.val
  let r:=choose mode .backward p 0
  choose mode .ack r 0

 def chance (mode : Mode) (cs : Fin 8) (ps : Fin 4) (r : Fin 2) : Rat :=
  ((∑ b:Fin (bridgeDenom mode),∑ t:Fin 4,
     if observe (selectedRound mode (source cs ps r) b t)=some r then 1 else 0 : Nat):Rat)
       / (bridgeDenom mode*4)

 def epsilon : Mode → Rat | .clean=>0 | .noisy=>1/4 | .erasing=>0 | .wrong=>1

 theorem C1_T4_exact_command_probability :
    ∀ mode cs ps r, waiting cs=false → mode≠Mode.erasing →
    chance mode cs ps r =
      if visible ps=r then 1-epsilon mode*p (hidden ps)
      else (1-epsilon mode)*p (hidden ps) := by native_decide

 theorem C1_T4_clean_lower : ∀ cs ps r,waiting cs=false → (1:Rat)/2≤chance .clean cs ps r := by native_decide
 theorem C1_T4_noisy_lower : ∀ cs ps r,waiting cs=false → (3:Rat)/8≤chance .noisy cs ps r := by native_decide
 theorem C1_T4_noisy_not_half : chance .noisy 0 1 1=3/8 ∧ chance .noisy 0 1 1<1/2 := by native_decide
 theorem C1_T4_erasure_lower : ∀ cs ps r,waiting cs=false → (1:Rat)/4≤chance .erasing cs ps r := by native_decide
 theorem C1_T4_erasure_exact : ∀ cs ps r,waiting cs=false →
    chance .erasing cs ps r=(if visible ps=r then 1 else p (hidden ps))/2 := by native_decide

/-- Universal support guarantee is truthful readback, NOT hitting the requested
bit at every sample. It is conditional on reaching the end without fault. -/
 theorem C1_T4_acknowledgment_truth :
    ∀ mode cs ps r (b:Fin (bridgeDenom mode)) (t:Fin 4), waiting cs=false →
    let y:=selectedRound mode (source cs ps r) b t
    y.fault=none →
      y.message=visible y.plant ∧ lastAck y.controller=decide (y.message.val=1) ∧
      waiting y.controller=false ∧ lastCommand y.controller=decide (r.val=1) ∧
      hidden y.plant= !hidden ps := by native_decide

 theorem C1_T4_command_not_forced :
    observe (selectedRound .clean (source 0 1 1)
      (⟨0, by native_decide⟩ : Fin (bridgeDenom .clean)) 3)=some 0 := by native_decide

 theorem C1_T4_no_phase_fault :
    ∀ mode cs ps r (b:Fin (bridgeDenom mode)) (t:Fin 4),waiting cs=false →
    let y:=selectedRound mode (source cs ps r) b t
    y.fault=none ∨ y.fault=some (.forward,.erased) := by native_decide

 theorem C1_T4_forward_input_discharge : ∀ (mode : Mode) cs ps r,
    waiting cs=false →
    let e:=choose mode .encode (source cs ps r) 0
    e.fault=none ∧ waiting e.controller=true ∧ e.message.val=1-r.val := by native_decide

 theorem C1_T4_receiver_input_discharge :
    ∀ mode cs ps r (b:Fin (bridgeDenom mode)),waiting cs=false →
    let e:=choose mode .encode (source cs ps r) 0
    let f:=choose mode .forward e b.val
    f.fault=none → f.controller=e.controller ∧ f.plant=ps ∧ f.message.val<2 := by native_decide

 theorem C1_T4_return_input_discharge :
    ∀ mode cs ps r (b:Fin (bridgeDenom mode)) (t:Fin 4),waiting cs=false →
    let e:=choose mode .encode (source cs ps r) 0
    let f:=choose mode .forward e b.val
    let y:=choose mode .plant f t.val
    y.fault=none → y.message=visible y.plant ∧ waiting y.controller=true := by native_decide

end C1.Protocol.Model
