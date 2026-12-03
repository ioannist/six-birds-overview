import C2.Control.Region
import C2.Control.Policies

/-! Cached finite native-port table used by the analytical C2 invariant. -/
namespace C2.Control.Laboratory
open C1 C1.Execution C1.FiniteLaw

def canonical (p : C2.Policy) : C2.Config := ⟨⟨.clean,false,true,true,true⟩,p,true,true,true⟩
def answers (t : Fin 4) : Key → Option Nat := fun _=>some t.val

/-- The native view without the irrelevant work coordinate. -/
def shape (v : C2.Native.View) :=
  (v.controller,v.plant,v.forward,v.backward,v.used,v.fault,v.output)

def shell (cs : Fin 8) (ps : Fin 4) : C2.Live :=
  {controller:=some cs,plant:=some ps,forward:=some 0,backward:=some 0,last:=some 0}

def expectedNative (ph : C1.Protocol.Phase) (cs : Fin 8) (ps : Fin 4)
    (b : Fin 2) (t : Fin 4) :=
  let a:=C1.Protocol.Model.choose .clean ph ⟨cs,ps,b,none⟩
    (if ph==C1.Protocol.Phase.plant then t.val else 0)
  (some a.controller,some a.plant,some (0:Fin 1),some (0:Fin 1),some C2.Used.empty,
    a.fault,if a.fault.isSome then none else some a.message)

/-- Exhaustive table for the actual C1 native ports. -/
theorem C2_T3_native_finite_table :
    ∀ ph cs ps b t,
    shape (C2.Native.view (C2.Native.invoke (canonical C2.complement).native
      (shell cs ps) ph b 0 (fun k _=>answers t k)))=expectedNative ph cs ps b t := by
  intro ph cs ps b t
  fin_cases ph <;> fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;> rfl

/-- Compact normal form for a valid encode call.  Keeping this finite reduction
in the table module prevents downstream invariant proofs from unfolding the
entire vendor C1 controller implementation. -/
def expectedEncode (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :=
  (some (C1.Laboratory.packController (b==1) (C1.Laboratory.lastAck cs) true),
    some ps,some (0:Fin 1),some (0:Fin 1),some C2.Used.empty,
    (none : Option C1.Protocol.Failure),
    some (⟨1-b.val,by omega⟩ : Fin 2))

def encodeView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) : C2.Native.View :=
  ⟨some (C1.Laboratory.packController (b==1) (C1.Laboratory.lastAck cs) true),
    some ps,some 0,some 0,some C2.Used.empty,none,
    some ⟨1-b.val,by omega⟩,0⟩

theorem shape_encodeView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :
    shape (encodeView cs ps b)=expectedEncode cs ps b := rfl

theorem encode_controller_facts (cs : Fin 8) (b old : Fin 2)
    (h : cs.val / 2 % 2 = old.val) :
    let next := C1.Laboratory.packController
      (b==1) (C1.Laboratory.lastAck cs) true
    C1.Laboratory.waiting next=true ∧
      next.val/4=b.val ∧ next.val/2%2=old.val := by
  fin_cases cs <;> fin_cases b <;> fin_cases old <;>
    simp [C1.Laboratory.packController,C1.Laboratory.lastAck,
      C1.Laboratory.waiting] at h ⊢

theorem expectedNative_encode (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (h:C1.Laboratory.waiting cs=false) :
    expectedNative .encode cs ps b t=expectedEncode cs ps b := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting] at h ⊢ <;> rfl

def expectedForward (cs : Fin 8) (ps : Fin 4) :=
  (some cs,some ps,some (0:Fin 1),some (0:Fin 1),some C2.Used.empty,
    (none : Option C1.Protocol.Failure),some (⟨cs.val/4,by omega⟩ : Fin 2))

def forwardView (cs : Fin 8) (ps : Fin 4) : C2.Native.View :=
  ⟨some cs,some ps,some 0,some 0,some C2.Used.empty,none,
    some ⟨cs.val/4,by omega⟩,0⟩

theorem shape_forwardView (cs : Fin 8) (ps : Fin 4) :
    shape (forwardView cs ps)=expectedForward cs ps := rfl

theorem expectedNative_forward (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (h:C1.Laboratory.waiting cs=true) (hb:b.val=1-cs.val/4) :
    expectedNative .forward cs ps b t=expectedForward cs ps := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting] at h hb ⊢ <;> rfl

def plantState (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4) : Fin 4 :=
  (C1.Protocol.Model.choose .clean .plant ⟨cs,ps,b,none⟩ t.val).plant

def plantOutput (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4) : Fin 2 :=
  (C1.Protocol.Model.choose .clean .plant ⟨cs,ps,b,none⟩ t.val).message

def expectedPlant (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4) :=
  (some cs,some (plantState cs ps b t),some (0:Fin 1),some (0:Fin 1),
    some C2.Used.empty,(none : Option C1.Protocol.Failure),
    some (plantOutput cs ps b t))

def plantView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4) : C2.Native.View :=
  ⟨some cs,some (plantState cs ps b t),some 0,some 0,some C2.Used.empty,
    none,some (plantOutput cs ps b t),0⟩

theorem shape_plantView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4) :
    shape (plantView cs ps b t)=expectedPlant cs ps b t := rfl

theorem expectedNative_plant (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (hw:C1.Laboratory.waiting cs=true)
    (hc:ps.val/2=cs.val/2%2) :
    expectedNative .plant cs ps b t=expectedPlant cs ps b t := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting] at hw hc ⊢ <;> rfl

theorem plantOutput_state (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (hw:C1.Laboratory.waiting cs=true)
    (hc:ps.val/2=cs.val/2%2) :
    (plantOutput cs ps b t).val=(plantState cs ps b t).val/2 := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting] at hw hc ⊢ <;> rfl

def transportView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) : C2.Native.View :=
  ⟨some cs,some ps,some 0,some 0,some C2.Used.empty,none,some b,0⟩

def expectedTransport (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :=
  (some cs,some ps,some (0:Fin 1),some (0:Fin 1),some C2.Used.empty,
    (none : Option C1.Protocol.Failure),some b)

theorem shape_transportView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :
    shape (transportView cs ps b)=expectedTransport cs ps b := rfl

theorem expectedNative_backward (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (hw:C1.Laboratory.waiting cs=true) (hb:b.val=ps.val/2) :
    expectedNative .backward cs ps b t=expectedTransport cs ps b := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting] at hw hb ⊢ <;> rfl

def ackController (cs : Fin 8) (b : Fin 2) : Fin 8 :=
  C1.Laboratory.packController (cs.val/4=1) (b==1) false

def ackView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) : C2.Native.View :=
  ⟨some (ackController cs b),some ps,some 0,some 0,some C2.Used.empty,
    none,some b,0⟩

def expectedAck (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :=
  (some (ackController cs b),some ps,some (0:Fin 1),some (0:Fin 1),
    some C2.Used.empty,(none : Option C1.Protocol.Failure),some b)

theorem shape_ackView (cs : Fin 8) (ps : Fin 4) (b : Fin 2) :
    shape (ackView cs ps b)=expectedAck cs ps b := rfl

theorem expectedNative_ack (cs : Fin 8) (ps : Fin 4) (b : Fin 2) (t : Fin 4)
    (hw:C1.Laboratory.waiting cs=true) :
    expectedNative .ack cs ps b t=expectedAck cs ps b := by
  fin_cases cs <;> fin_cases ps <;> fin_cases b <;> fin_cases t <;>
    simp [C1.Laboratory.waiting,ackController,C1.Laboratory.packController] at hw ⊢ <;> rfl

theorem ackController_facts (cs : Fin 8) (b : Fin 2)
    (hw:C1.Laboratory.waiting cs=true) :
    C1.Laboratory.waiting (ackController cs b)=false ∧
      (ackController cs b).val/4=cs.val/4 ∧
      (ackController cs b).val/2%2=b.val := by
  fin_cases cs <;> fin_cases b <;>
    simp [C1.Laboratory.waiting,ackController,C1.Laboratory.packController] at hw ⊢

/-- `finishNative.next` is independent of native work and therefore depends
only on the cached seven-field view shape. -/
theorem finishNative_next_of_shape (p : C2.Prepared) (v w : C2.Native.View)
    (h:shape v=shape w) :
    (C2.finishNative p v).next=(C2.finishNative p w).next := by
  cases p with | mk live phase input cost pin pout =>
  cases v with | mk vc vp vf vb vu vfa vo vw =>
  cases w with | mk wc wp wf wb wu wfa wo ww =>
  simp [shape] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases vu <;> cases vfa <;> cases vo <;> cases phase <;>
    simp [C2.finishNative]
  all_goals split <;> rfl

theorem selected_of_call_shape (c : C2.Config) (s : C2.Live) (m : C2.Move)
    (answer : Key → Option Nat) (prep : C2.Prepared) (v : C2.Native.View)
    (hp:C2.prepare c s m=.call prep)
    (hv:shape (C2.Native.view (C2.Native.invoke c.native prep.live
      (C2.nativePhase prep.phase) prep.input 0 (fun k _=>answer k)))=shape v) :
    C2.selected c s m answer=(C2.finishNative prep v).next := by
  simp only [C2.selected,C2.stepAt,hp]
  exact finishNative_next_of_shape _ _ _ hv

end C2.Control.Laboratory
