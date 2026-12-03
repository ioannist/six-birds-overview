import C4.Receipt.Concrete

/-! The typed audit erasure splits the SAME current event into runtime, local
workspaces, common shell, primitive and account/status cells. Neither shell nor
any actor view contains the complete event. Raw JSON validation is a separately
executed boundary, not a universal parser theorem. -/
namespace C4.Receipt.Views
open C4.Receipt.Concrete
open C4.Builder
structure RuntimePart where
 index : Fin 944
 record : List Nat
 control : C4.Deployment.Control
 deriving DecidableEq,Repr
structure Shell where
 walletA : Nat
 walletB : Nat
 mode : Nat
 publication : Option (List Nat)
 peerA : Option (List Nat)
 peerB : Option (List Nat)
 source : List Nat
 programA : List Nat
 programB : List Nat
 mask : Fin 2
 rightsA : Rights
 rightsB : Rights
 indexA : Nat
 indexB : Nat
 rollback : C4.History.Rollback.State
 work : List Nat
 reserves : List Nat
 deriving DecidableEq,Repr

def runtime (s:Snapshot):RuntimePart:=⟨s.nativeIndex,s.nativeRecord,s.control⟩
def shell (s:Snapshot):Shell:=⟨s.walletA,s.walletB,s.hostMode,s.publication,s.peerA,s.peerB,
 s.source,s.programA,s.programB,s.mask,s.rightsA,s.rightsB,s.indexA,s.indexB,s.rollback,s.work,s.reserves⟩
def join (p:RuntimePart) (a b:Work) (r:Shell):Snapshot:=
 ⟨p.index,p.record,p.control,a,b,r.walletA,r.walletB,r.mode,r.publication,r.peerA,r.peerB,
 r.source,r.programA,r.programB,r.mask,r.rightsA,r.rightsB,r.indexA,r.indexB,r.rollback,r.work,r.reserves⟩
 theorem C4_T5_snapshot_from_its_parts (s:Snapshot):join (runtime s) s.a s.b (shell s)=s:=by cases s;rfl

inductive Cell where
 | input (command:Nat)(ticket:Fin 4)
 | native (part:RuntimePart)
 | workspace (store:Work)
 | common (part:Shell)
 | primitive (p:Primitive)
 | result (admitted:Bool)(fault:Option String)(work debit:List Nat)
 deriving DecidableEq,Repr

def cell (r:CheckedEvent):Nat→Cell
 | 0=>.input r.event.command r.event.ticket
 | 1=>.native (runtime r.event.before)
 | 2=>.native (runtime r.event.after)
 | 3=>.workspace r.event.before.a
 | 4=>.workspace r.event.after.a
 | 5=>.workspace r.event.before.b
 | 6=>.workspace r.event.after.b
 | 7=>.common (shell r.event.before)
 | 8=>.common (shell r.event.after)
 | 9=>.primitive r.primitive
 | _=>.result r.event.admitted r.event.fault r.event.workDelta r.event.debit

def fromCells (f:Nat→Option Cell):Option CheckedEvent:= do
 let .input cmd ticket←f 0 | none
 let .native p←f 1 | none
 let .native q←f 2 | none
 let .workspace a←f 3 | none
 let .workspace a'←f 4 | none
 let .workspace b←f 5 | none
 let .workspace b'←f 6 | none
 let .common r←f 7 | none
 let .common r'←f 8 | none
 let .primitive op←f 9 | none
 let .result adm fault w d←f 10 | none
 pure ⟨⟨join p a b r,join q a' b' r',cmd,ticket,adm,fault,w,d⟩,op⟩

 theorem C4_T5_event_reassembly (r:CheckedEvent):
 fromCells (fun j=>some (cell r j))=some r:=by
 rcases r with ⟨⟨s,t,cmd,ticket,adm,fault,w,d⟩,p⟩
 cases s
 cases t
 rfl

 def expected (rows:List CheckedEvent) (key:Nat):Option Cell:=
 (rows[key/11]?).map (fun r=>cell r (key%11))
 def CellMeaning (rows:List CheckedEvent) (xs:List (Nat×Cell)):Prop:=
 ∀ x∈xs,expected rows x.1=some x.2
 def Complete (rows:List CheckedEvent) (xs:List (Nat×Cell)):Prop:=
 ∀ k∈List.range (rows.length*11),k∈xs.map Prod.fst
 instance (rows:List CheckedEvent) (xs:List (Nat×Cell)) : Decidable (CellMeaning rows xs) := by unfold CellMeaning;infer_instance
 instance (rows:List CheckedEvent) (xs:List (Nat×Cell)) : Decidable (Complete rows xs) := by unfold Complete;infer_instance

 theorem C4_T5_cell_values_coherent (rows:List CheckedEvent) (xs:List (Nat×Cell))
 (h:CellMeaning rows xs):C4.Audit.Coherent xs:=by
 intro a ha b hb eq
 have left:=h a ha
 have right:=h b hb
 rw [eq] at left
 exact Option.some.inj (left.symm.trans right)

 theorem C4_T5_received_merge (rows:List CheckedEvent) (xs:List (Nat×Cell))
 (h:CellMeaning rows xs) (covered:Complete rows xs) (k:Nat) (hk:k<rows.length*11):
 C4.Audit.lookup xs k=expected rows k:=by
 obtain ⟨⟨key,v⟩,hv,eq⟩:=List.mem_map.mp (covered k (List.mem_range.mpr hk))
 change key=k at eq
 subst key
 have sem:=h (k,v) hv
 rw [sem]
 exact C4.Audit.C4_T5_lookup_complete xs (C4_T5_cell_values_coherent rows xs h) k v hv

 theorem C4_T5_two_agreeing_sources_not_two_executions (rows:List CheckedEvent)
 (xs ys:List (Nat×Cell)) (hx:CellMeaning rows xs) (hy:CellMeaning rows ys):
 CellMeaning rows (xs++ys):=by
 intro c hc
 rcases List.mem_append.mp hc with hc|hc
 · exact hx c hc
 · exact hy c hc
end C4.Receipt.Views
