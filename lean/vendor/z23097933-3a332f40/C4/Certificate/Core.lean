import C4.Receipt.Views
import C4.Receipt.Core
import C4.Builder.Integration
import C4.Flatten.Core
import C4.Examples.CodecContract

/-! Final assembly on the previously selected typed schema. No new operational
interpreter and no axiom called `mutualOntogenesis` are introduced. -/
namespace C4.Certificate
open C4.Builder C4.Receipt.Concrete

abbrev Whole := C4.Receipt.Views.RuntimePart × Work × Work × C4.Receipt.Views.Shell

def enclose (s : Snapshot) : Whole :=
 (C4.Receipt.Views.runtime s,s.a,s.b,C4.Receipt.Views.shell s)
def restore (w : Whole) : Snapshot :=
 C4.Receipt.Views.join w.1 w.2.1 w.2.2.1 w.2.2.2

theorem C4_T7_whole_readback (s : Snapshot) : restore (enclose s)=s :=
 C4.Receipt.Views.C4_T5_snapshot_from_its_parts s

theorem C4_T7_retains_all_selected_readouts {V : Type} (r : Snapshot → V) (s : Snapshot) :
 r (restore (enclose s))=r s := by rw [C4_T7_whole_readback]

theorem C4_T7_no_hidden_compression : Function.Injective enclose := by
 intro s t h
 have eq:=congrArg restore h
 simpa only [C4_T7_whole_readback] using eq

/-- Data, not proofs of the desired aggregate conclusion. The same actual
snapshots are used by native, builder, account and audit meanings. -/
structure Evidence where
 initial : Snapshot
 final : Snapshot
 events : List CheckedEvent
 cells : List (Nat × C4.Receipt.Views.Cell)
 deriving DecidableEq,Repr

def Common (e : Evidence) : Prop :=
 Corresponds e.initial e.final e.events ∧
 C4.Receipt.Views.CellMeaning e.events e.cells ∧
 C4.Receipt.Views.Complete e.events e.cells
instance (e : Evidence) : Decidable (Common e) := by unfold Common;infer_instance

def builderB (m : Fin 2) : Work :=
 (C4.Builder.run .B (some [0,1,2]) m allRights (program .B) fresh).next

def builderA (m : Fin 2) : Work :=
 (C4.Builder.run .A (builderB m).table 0 allRights (program .A) fresh).next

/-- Concrete equations tying the declared origin and returned workspaces to
independently defined builder semantics. Native rows and transfer occurrences
are separately checked by Common, not inferred from these endpoint equations. -/
def ReciprocalLinks (s t : Snapshot) : Prop :=
 s.source=[0,1,2] ∧ s.programA=program .A ∧ s.programB=program .B ∧
 s.rightsA=allRights ∧ s.rightsB=allRights ∧ s.a=fresh ∧ s.b=fresh ∧
 t.mask=s.mask ∧ t.a=builderA s.mask ∧ t.b=builderB s.mask ∧
 t.peerB=some s.source ∧ t.peerA=t.b.table ∧
 t.a.committed=some t.control.activeA ∧ t.b.committed=some t.control.activeB ∧
 t.control.mode=8 ∧ t.hostMode=8 ∧
 s.control.activeA=[16,0] ∧ s.control.activeB=[32,0] ∧ s.control.mode=0
instance (s t : Snapshot) : Decidable (ReciprocalLinks s t) := by
 unfold ReciprocalLinks;infer_instance

def reciprocalCheck (e:Evidence):Bool := decide (Common e ∧ ReciprocalLinks e.initial e.final)

theorem C4_T7_reciprocal_check_iff (e:Evidence):
 reciprocalCheck e=true ↔ Common e ∧ ReciprocalLinks e.initial e.final := by
 simp [reciprocalCheck]

structure Pair where
 initial : Whole
 final : Whole
 events : List CheckedEvent
 cells : List (Nat × C4.Receipt.Views.Cell)

def assemble (e : Evidence) : Pair := ⟨enclose e.initial,enclose e.final,e.events,e.cells⟩

def exchange (s : Snapshot) (x : List Nat) : Option (List Nat) :=
 (C4.Examples.Codec.interpret s.control.activeA x).bind
   (C4.Examples.Codec.interpret s.control.activeB)

def bcode (m:Fin 2):List Nat := [33,m.val]
def acode (m:Fin 2):List Nat := [17,m.val]

theorem C4_T7_builder_returns (m:Fin 2) :
 (builderA m).committed=some (acode m) ∧ (builderB m).committed=some (bcode m) := by
 fin_cases m <;> decide

theorem C4_T7_linked_installed_pair {s t:Snapshot} (h:ReciprocalLinks s t) :
 t.control.activeA=acode s.mask ∧ t.control.activeB=bcode s.mask := by
 rcases h with ⟨hs,hpa,hpb,hra,hrb,ha,hb,hm,hta,htb,hpeerB,hpeerA,hca,hcb,hmode,hhost,holdA,holdB,holdMode⟩
 have pair:=C4_T7_builder_returns s.mask
 have ca : some t.control.activeA=some (acode s.mask) := by
  rw [←hca,hta];exact pair.1
 have cb : some t.control.activeB=some (bcode s.mask) := by
  rw [←hcb,htb];exact pair.2
 exact ⟨Option.some.inj ca,Option.some.inj cb⟩

/-- Two directions of formation depend on the stipulated blank workspace and
language. This is not necessity over every possible larger host. -/
theorem C4_T7_blank_peer_absence (role:Role) (m:Fin 2) (ops:List Nat) :
 (C4.Builder.run role none m allRights ops fresh).next.committed=none :=
 C4_T4_all_words_need_input role ops m allRights

/-- A supplied-code start explicitly fails the stronger blank-origin gate. -/
theorem C4_T7_stocked_start_not_reciprocal {s t:Snapshot}
 (stocked:s.a.committed≠none) : ¬ ReciprocalLinks s t := by
 intro h
 rcases h with ⟨_,_,_,_,_,ha,_,_⟩
 apply stocked
 rw [ha]
 rfl
end C4.Certificate

namespace C4.Certificate
open C4.Receipt.Concrete
/-- The weaker stocked-source target has the same protected ready interface,
not the same genesis or initial resources. -/
def StockedLinks (s t:Snapshot) : Prop :=
 s.a.committed=some (acode s.mask) ∧ s.b.committed=some (bcode s.mask) ∧
 t.a=s.a ∧ t.b=s.b ∧ t.control.activeA=acode s.mask ∧
 t.control.activeB=bcode s.mask ∧ t.control.mode=8
instance (s t:Snapshot) : Decidable (StockedLinks s t) := by unfold StockedLinks;infer_instance

theorem C4_T7_stocked_endpoint (e:Evidence) (common:Common e)
 (h:StockedLinks e.initial e.final):
 (∀ b a:Fin 2,exchange e.final [b.val,a.val]=some [b.val,a.val]) ∧
 ¬ ReciprocalLinks e.initial e.final := by
 rcases h with ⟨ha,hb,hta,htb,ca,cb,hm⟩
 constructor
 · intro b a
   unfold exchange
   rw [ca,cb]
   exact C4.Builder.Integration.C4_T4_frame_each_mask e.initial.mask b a
 · apply C4_T7_stocked_start_not_reciprocal
   simp [ha]
end C4.Certificate

namespace C4.Certificate
open C4.Receipt.Concrete

def FinalFacts (e:Evidence):Prop :=
 let p:=assemble e
 restore p.initial=e.initial ∧ restore p.final=e.final ∧
 Corresponds (restore p.initial) (restore p.final) p.events ∧
 (∀ b a:Fin 2,exchange (restore p.final) [b.val,a.val]=some [b.val,a.val]) ∧
 (∀ k:Nat,k<p.events.length*11 →
   C4.Audit.lookup p.cells k=C4.Receipt.Views.expected p.events k) ∧
 (∀ v:Snapshot→Int,((word p.events).map (C4.History.change v)).sum=
   v (restore p.final)-v (restore p.initial))
end C4.Certificate
