import C1.Receipt.Append

/-! Finite own-decoder upkeep versus an openly external service. Code/supplies
are given, not produced from nothing. Physical origin and maintenance are outside
these actual finite mathematical operations. -/
namespace C1.Realizer
open C1 Execution

inductive Origin where
  | local | outside
  deriving DecidableEq, Repr

inductive Failure where
  | executionDenied | engineAbsent | repairDenied | backupAbsent | badBackup
  | serviceAbsent | badService
  deriving DecidableEq, Repr

inductive Event where
  | repaired (old new : List Bool)
  | localRun (input output:Bool)
  | serviceRun (input:Bool) (output:Option Bool)
  deriving DecidableEq, Repr

structure Task where
  input:Bool
  origin:Origin
  code:List Bool
  backup:List Bool
  engine:Bool
  backupPresent:Bool
  executeRight:Bool
  repairRight:Bool
  servicePresent:Bool
  serviceTable:List Bool
  deriving DecidableEq, Repr

structure Result where
  code:List Bool
  output:Option Bool
  fault:Option Failure
  events:List Event
  localWork:Nat
  outsideWork:Nat
  deriving DecidableEq, Repr

/-- Literal linked search, with an end-test cost on exhausted tables. -/
def lookup : List Bool → Nat → Option Bool × Nat
  | [],_ => (none,1)
  | b::_,0 => (some b,1)
  | _::bs,n+1 => let r:=lookup bs n; (r.1,r.2+1)

def index (b:Bool) : Nat := if b then 1 else 0

def canonical : List Bool := [true,false]

def execute (t:Task) : Result :=
  if !t.executeRight then ⟨t.code,none,some .executionDenied,[],2,0⟩ else
  match t.origin with
  | .outside =>
    if !t.servicePresent then ⟨t.code,none,some .serviceAbsent,[],2,0⟩ else
    let r:=lookup t.serviceTable (index t.input)
    ⟨t.code,r.1,if r.1.isSome then none else some .badService,
      [.serviceRun t.input r.1],2,r.2+2⟩
  | .local =>
    if !t.engine then ⟨t.code,none,some .engineAbsent,[],2,0⟩ else
    let pre:=t.code.length+3
    if t.code=canonical then
      let r:=lookup t.code (index t.input)
      ⟨t.code,r.1,none,[.localRun t.input (!t.input)],pre+r.2+1,0⟩
    else if !t.repairRight then ⟨t.code,none,some .repairDenied,[],pre,0⟩
    else if !t.backupPresent then ⟨t.code,none,some .backupAbsent,[],pre,0⟩
    else
      let copied:=t.backup.map id
      let work:=pre+2*t.backup.length+2
      if copied≠canonical then ⟨t.code,none,some .badBackup,[],work,0⟩ else
      let r:=lookup copied (index t.input)
      ⟨copied,r.1,none,[.repaired t.code copied,.localRun t.input (!t.input)],work+r.2+1,0⟩

/-- Independent direct judgment of the successful two-entry decoder and repair.
Failures are checked by the actual partial function, not recast as success. -/
inductive Decodes : List Bool → Bool → Bool → Prop where
  | zero (a b:Bool) : Decodes [a,b] false a
  | one (a b:Bool) : Decodes [a,b] true b

theorem decoder_spec (b:Bool) : Decodes canonical b (!b) := by
  cases b
  · exact .zero true false
  · exact .one true false

theorem C1_T5_decoder_lookup (xs:List Bool) (b out:Bool) (h:Decodes xs b out) :
    (lookup xs (index b)).1=some out := by
  cases h <;> rfl

def sample (b:Bool) (o:Origin) : Task :=
  ⟨b,o,[false,false],canonical,true,true,true,true,true,canonical⟩

theorem C1_T5_local_maintained (b:Bool) :
    (execute (sample b .local)).output=some (!b) ∧
    .repaired [false,false] canonical∈(execute (sample b .local)).events := by
  cases b <;> native_decide

theorem C1_T5_external_same_function (b:Bool) :
    (execute (sample b .outside)).output=(execute (sample b .local)).output ∧
    (execute (sample b .outside)).outsideWork>0 := by
  cases b <;> native_decide

theorem C1_T5_different_executors (b:Bool) :
    .localRun b (!b)∈(execute (sample b .local)).events ∧
    .serviceRun b (some (!b))∈(execute (sample b .outside)).events ∧
    (execute (sample b .local)).events≠(execute (sample b .outside)).events := by
  cases b <;> decide

theorem C1_T5_missing_backup (b:Bool) :
    (execute {sample b .local with backupPresent:=false}).fault=some .backupAbsent := by
  cases b <;> decide

theorem C1_T5_missing_service (b:Bool) :
    (execute {sample b .outside with servicePresent:=false}).fault=some .serviceAbsent := by
  cases b <;> decide

theorem C1_T5_repair_permission (b:Bool) :
    (execute {sample b .local with repairRight:=false}).fault=some .repairDenied := by
  cases b <;> decide

theorem C1_T5_operation_without_repair (b:Bool) :
    (execute {sample b .local with code:=canonical,backupPresent:=false}).output=some (!b) := by
  cases b <;> decide

theorem C1_T5_wrong_service (b:Bool) :
    (execute {sample b .outside with serviceTable:=[b,b]}).output=some b ∧ b≠(!b) := by
  cases b <;> decide

/-- Successful outside support is an honest dependency, not local upkeep. -/
theorem C1_T5_outside_not_local_repair (b:Bool) :
    ¬∃ a c, .repaired a c∈(execute (sample b .outside)).events := by
  cases b <;> simp [execute,sample,lookup,index]

/-- Actual external access wrapper: service output crosses the same gate as an
ordinary finite-valued source, with an explicit declared service key. -/
def serviceKey : Key := ⟨9,0,1⟩
def serviceContext : Context := ⟨true,true,[⟨serviceKey,true,true,0,false⟩]⟩
def serviceProgram : Access.Program Bool :=
  .ask serviceKey 2 (by decide) (fun t=>.ret (decide (t.val=1)))
def serviceReply (b:Bool) : Provider := fun k _=>
  if k=serviceKey then ((lookup canonical (index b)).1.map (fun x=>if x then 1 else 0)) else none

theorem C1_T5_service_gate_actual (b:Bool) :
    (Access.eval serviceContext [serviceKey] 0 (serviceReply b) serviceProgram []).value=.ok (!b) ∧
    (Access.eval serviceContext [serviceKey] 0 (serviceReply b) serviceProgram []).records.length=1 := by
  cases b <;> native_decide

theorem C1_T5_service_not_admitted (b:Bool) :
    (Access.eval serviceContext [] 0 (serviceReply b) serviceProgram []).value=
      .error Mediation.BridgeFault.undeclaredAccess := by
  cases b <;> native_decide

end C1.Realizer
