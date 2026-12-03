import C1.Ported
import B2.InhabitedNode
import B2.Examples.SharedMachine

/-! Lossless Dirac lift of the actual native response. Its finite output carrier
is the reached image of all finitely many one-command requests at this budget.
Thus native undefinedness, refusal, trace and remaining budget are not collapsed.
This adapter does not claim a bridge or transfer B2 external-credit obligations. -/
namespace C1.B2Adapter
open scoped BigOperators
open B2

variable {σ : Signature} {X : Type}

def nativeRun (N : Handoff.Node σ X) (budget : Nat)
    (request : Fin N.active.data.states × σ.Command) : Runtime.Run σ N.active.data.states :=
  Runtime.execute N.active.engine N.active.data.table N.active.policy N.active.environment
    [request.2] request.1 budget

 def replies (N : Handoff.Node σ X) (budget : Nat) : Finset (Runtime.Run σ N.active.data.states) :=
  Finset.univ.image (nativeRun N budget)

 abbrev Reply (N : Handoff.Node σ X) (budget : Nat) :=
  {r : Runtime.Run σ N.active.data.states // r ∈ replies N budget}

 def response (N : Handoff.Node σ X) (budget : Nat)
    (request : Fin N.active.data.states × σ.Command) : Reply N budget :=
  ⟨nativeRun N budget request,Finset.mem_image.mpr ⟨request,by simp,rfl⟩⟩

 def kernel (N : Handoff.Node σ X) (budget : Nat) :
    LadderCompose.StochasticKernel (Fin N.active.data.states × σ.Command) (Reply N budget) :=
  Weighted.Row.kernel (fun r => Weighted.Row.point (response N budget r))

 theorem C1_T1_b2_exact_dirac (N : Handoff.Node σ X) (b : Nat)
    (r : Fin N.active.data.states × σ.Command) (y : Reply N b) :
    kernel N b r y = if y.val=nativeRun N b r then 1 else 0 := by
  simp [kernel,Weighted.Row.kernel,Weighted.Row.point_law,response,Subtype.ext_iff]

 theorem C1_T1_b2_recorded (N : Handoff.Node σ X) (b : Nat)
    (r : Fin N.active.data.states × σ.Command) :
    Runtime.Executes N.active.engine N.active.data.table N.active.policy N.active.environment
      [r.2] r.1 b (response N b r).val := Runtime.B2_T4_execution _ _ _ _ _ _ _

 theorem C1_T1_b2_budget (N : Handoff.Node σ X) (b : Nat)
    (r : Fin N.active.data.states × σ.Command) :
    (response N b r).val.spent+(response N b r).val.remaining=b :=
  (C1_T1_b2_recorded N b r).conservation

 theorem C1_T1_b2_semantic (N : Handoff.Node σ X) (b : Nat)
    (r : Fin N.active.data.states × σ.Command)
    (hb : σ.commands+N.active.data.states≤b) :
    (response N b r).val.stop.result =
      some ((Runtime.system N.active.engine N.active.data.table).step r.2 r.1) := by
  have h:=Runtime.B2_T5_budgeted N.active.engine N.active.data.table N.active.policy
    N.active.environment [r.2] r.1 b N.active.allowed (by simpa using hb)
  simpa [response,nativeRun,B2.run] using h

 theorem C1_T1_b2_read (N : Handoff.Node σ X) (i : σ.Observation)
    (x : Fin N.active.data.states) (b : Nat) (hb : i.val+x.val+2≤b) :
    Runtime.observe N.active.data.table N.active.policy N.active.environment i x b =
      .ok (Runtime.evaluateRead N.active.data.table i x) := N.active.observe i x b hb

 theorem C1_T1_b2_initial (N : Handoff.Node σ X) :
    Nonempty (Fin N.active.data.states) := Handoff.node_inhabited N

 theorem C1_T1_b2_history (N : Handoff.Node σ X) :
    History.AppendOnly N.prior N.submission.history := Handoff.node_history N

/- Concrete B2 node using the duplicate carrier and the inherited nonidentity
coordinate encoding. The actual induction, serializer, loader and producer are
unchanged B2 functions; provenance prefixes are supplied separately. -/
namespace Concrete
open B2.Examples.Shared

def small (x : Fin 4) : Fin 8 := ⟨x.val,by have h:=x.isLt; omega⟩
@[simp] theorem q_small (x : Fin 4) : q (small x)=x := by
  apply Fin.ext
  simp [q,small,Nat.mod_eq_of_lt x.isLt]

def coordinates : FiniteCarrier (Induction.Image q) where
  size := 4
  decode := fun x => Induction.lift q (small (encode x))
  encode := fun x => encode x.val
  decode_encode := by
    intro x
    apply Subtype.ext
    simp [Induction.lift,q_small,encode_involutive]
  encode_decode := by
    intro x
    simp [Induction.lift,q_small,encode_involutive]

def req : Runtime.Requirements := ⟨[7],[⟨91,1⟩]⟩
def policy : Runtime.Policy signature := ⟨fun _ => req,fun _ => req⟩
def dataBytes := Reciprocity.bytes coordinates
  (Reciprocity.checkedInduction (finCarrier 8) duplicate q duplicate_gates).system

set_option maxRecDepth 4096 in
def construction : Birth.Construction signature (Fin 8) where
  rawCarrier := finCarrier 8
  raw := duplicate
  nominal := 4
  lens := q
  gates := duplicate_gates
  coordinates := coordinates
  initial := 0
  policy := policy
  environment := ⟨[7],[⟨91,1⟩],100⟩
  allowed := by simp [Runtime.Allowed,Runtime.Policy.allRequirements,policy,req,signature]
  stored := by decide

/-- Empty external application scope is deliberately not an application claim. -/
def bridge : Application.ReadBridge signature construction.coordinates.size where
  inputs := 0
  scope := []
  state := Fin.elim0
  request := Fin.elim0
  observation := Fin.elim0
  target := fun i => Fin.elim0 i
  budget := Fin.elim0

def node : Handoff.Node signature (Fin 8) :=
  Handoff.canonical construction ⟨90,1⟩ ⟨91,1⟩
    ([0,1,2,3] : List (Fin 4)) [.truth]
    bridge ([0,1,2] : List (Fin 3)) 30 ⟨92,1⟩ ⟨93,1⟩ [] false (fun _=>true)

 theorem constructed_initial : node.active.initial.val=0 := by decide
 theorem constructed_realization : Certificates.RawRealization node.rawTask := Handoff.node_realization node
 theorem constructed_history : History.AppendOnly node.prior node.submission.history := Handoff.node_history node

end Concrete
end C1.B2Adapter
