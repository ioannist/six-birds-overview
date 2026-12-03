import C1.Execution

/-! C1's new finite controller/plant, not inherited experimental output.
The tables are compiled once; runtime evaluation reads stored constructors. -/
namespace C1.Laboratory
open C1 Weighted
open scoped BigOperators

abbrev Plant := Fin 4
abbrev Controller := Fin 8

def visible (x : Plant) : Fin 2 := ⟨x.val/2,by have h:=x.isLt; omega⟩
def hidden (x : Plant) : Bool := decide (x.val%2=1)
def packPlant (x : Fin 2) (h : Bool) : Plant :=
  ⟨2*x.val+(if h then 1 else 0),by have hx:=x.isLt; split <;> omega⟩
def threshold (h : Bool) : Nat := if h then 2 else 3

/-- Reference branch table; its mathematical law is specified independently below. -/
def plantRow (s : Plant) (u : Fin 2) : Row (Value 4 2) :=
  ⟨[(.inr (packPlant u (!hidden s),u),threshold (hidden s)),
    (.inr (packPlant (visible s) (!hidden s),visible s),4-threshold (hidden s))],
    by cases h:hidden s <;> simp [total,threshold,h]⟩

def plantCode : Table 4 2 2 := Table.tabulate plantRow

def p (h : Bool) : Rat := if h then 1/2 else 3/4

def plantLaw (s : Plant) (u : Fin 2) (y : Value 4 2) : Rat :=
  (if y=.inr (packPlant u (!hidden s),u) then p (hidden s) else 0) +
  (if y=.inr (packPlant (visible s) (!hidden s),visible s) then 1-p (hidden s) else 0)

 theorem plant_code_law : ∀ s u y, plantCode.kernel (s,u) y=plantLaw s u y := by native_decide

 def booleanParent : ParentClosure := semanticClosure (Fin 2) Bool
  (fun b a => if a.val=0 then b=false else b=true)

 def plant : Ported Plant (Fin 2) (Fin 2) (Fin 2) :=
  ⟨0,visible,plantCode.kernel,booleanParent,1,1⟩

 def plantGuarantee (s : Plant) (_ : Fin 2) : Value 4 2 → Prop
  | .inl _ => False
  | .inr (t,o) => o=visible t ∧ hidden t= !hidden s

 theorem C1_T1_plant_support : SupportContract plant (fun _ _ => True) plantGuarantee := by
  unfold SupportContract
  intro s u _ y hy
  change 0 < plantCode.kernel (s,u) y at hy
  rw [plant_code_law] at hy
  by_cases h₁ : y = .inr (packPlant u (!hidden s),u)
  · subst y
    simp [plantGuarantee, visible, hidden, packPlant] <;>
      fin_cases s <;> fin_cases u <;> decide
  · by_cases h₂ : y = .inr (packPlant (visible s) (!hidden s),visible s)
    · subst y
      simp [plantGuarantee, visible, hidden, packPlant] <;>
        fin_cases s <;> fin_cases u <;> decide
    · simp [plantLaw, h₁, h₂] at hy

 def plantSuccess (u : Fin 2) : Value 4 2 → Bool
  | .inl _ => false
  | .inr (t,_) => visible t==u

 def successProbability (s : Plant) (u : Fin 2) : Rat :=
  ∑ y, if plantSuccess u y then plant.kernel (s,u) y else 0

 theorem C1_T1_plant_exact_success : ∀ s u,
    successProbability s u = if visible s=u then 1 else p (hidden s) := by native_decide

 theorem C1_T1_plant_lower_bound : ∀ s u, (1:Rat)/2 ≤ successProbability s u := by native_decide

 theorem C1_T1_plant_initial : plant.initial=0 := rfl

 theorem plant_ticket_denominator : ∀ s u, total (plantCode.row s u).cells=4 := by native_decide

 theorem plant_ticket_meaning : ∀ (s : Plant) (u : Fin 2) (t : Fin 4),
    (plantCode.eval s u t.val).1 = some (if t.val<threshold (hidden s)
      then .inr (packPlant u (!hidden s),u)
      else .inr (packPlant (visible s) (!hidden s),visible s)) := by native_decide

 theorem plant_actual_support (s : Plant) (u : Fin 2) (t : Nat) (y : Value 4 2)
    (h : (plantCode.eval s u t).1=some y) : plantGuarantee s u y :=
  C1_T1_plant_support s u True.intro y (table_sample_in_support plantCode s u t y h)

 theorem coincident_outcomes : ∀ s, successProbability s (visible s)=1 := by native_decide

/-- Same public input state, different controlled public successor probabilities.
There is no autonomous kernel on the x port for all private states. -/
 theorem C1_T1_not_lumpable :
    visible (0:Plant)=visible 1 ∧ successProbability 0 1=3/4 ∧
      successProbability 1 1=1/2 := by native_decide

 theorem no_public_probability_factor :
    ¬ ∃ k : Fin 2 → Fin 2 → Rat, ∀ s u, k (visible s) u=successProbability s u := by
  rintro ⟨k,h⟩
  have h0:=h 0 1
  have h1:=h 1 1
  have he:=C1_T1_not_lumpable
  rw [he.1] at h0
  rw [he.2.1] at h0
  rw [he.2.2] at h1
  have := h0.symm.trans h1
  norm_num at this

 def lastCommand (s : Controller) : Bool := decide (4≤s.val)
 def lastAck (s : Controller) : Bool := decide ((s.val/2)%2=1)
 def waiting (s : Controller) : Bool := decide (s.val%2=1)
 def packController (r a w : Bool) : Controller :=
  ⟨(if r then 4 else 0)+(if a then 2 else 0)+(if w then 1 else 0),by
    cases r <;> cases a <;> cases w <;> decide⟩
 def bit (b : Bool) : Fin 2 := if b then 1 else 0
 def output (ack : Bool) (b : Bool) : Fin 4 :=
  ⟨(if ack then 2 else 0)+(if b then 1 else 0),by cases ack <;> cases b <;> decide⟩

 def controllerMeaning (s : Controller) (i : Fin 4) : Value 8 4 :=
  let ack := decide (2 ≤ i.val)
  let b := decide (i.val % 2 = 1)
  if ack==waiting s then
    if ack then .inr (packController (lastCommand s) b false,output true b)
    else .inr (packController b (lastAck s) true,output false (!b))
  else .inl .wrongPhase

 def controllerCode : Table 8 4 4 := Table.tabulate (fun s i => Row.point (controllerMeaning s i))
 def controller : Ported Controller (Fin 4) (Fin 4) Bool :=
  ⟨0,lastAck,controllerCode.kernel,booleanParent,0,1⟩

 theorem C1_T1_controller_law : ∀ s i y,
    controller.kernel (s,i) y = if y=controllerMeaning s i then 1 else 0 := by native_decide

 def controllerAssumption (s : Controller) (i : Fin 4) : Prop :=
  decide (2 ≤ i.val) = waiting s

 def controllerGuarantee (s : Controller) (i : Fin 4) (y : Value 8 4) : Prop :=
  match y with
  | .inl _ => False
  | .inr (t,o) =>
    if i.val<2 then waiting t=true ∧ lastCommand t=decide (i.val=1) ∧
      lastAck t=lastAck s ∧ o.val=1-i.val
    else waiting t=false ∧ lastCommand t=lastCommand s ∧
      lastAck t=decide (i.val=3) ∧ o.val=i.val

 theorem C1_T1_controller_support : SupportContract controller controllerAssumption controllerGuarantee := by
  unfold SupportContract
  intro s i ha y hy
  rw [C1_T1_controller_law] at hy
  by_cases h : y = controllerMeaning s i
  · subst y
    fin_cases s <;> fin_cases i <;>
      simp [controllerGuarantee, controllerMeaning, controllerAssumption, waiting,
        lastCommand, lastAck, packController, output] at ha ⊢
  · simp [h] at hy

theorem controller_phase_refusal : ∀ s i, ¬controllerAssumption s i →
    controller.kernel (s,i) (.inl .wrongPhase)=1 := by
  unfold controllerAssumption
  native_decide

 theorem controller_no_randomness : ∀ s i, total (controllerCode.row s i).cells=1 := by native_decide

 theorem controller_initial_ready : waiting controller.initial=false := by native_decide

  theorem C1_T1_controller_ticket (s : Controller) (i : Fin 4) :
    (controllerCode.eval s i 0).1=some (controllerMeaning s i) := by
  simp [C1_T1_table_value, controllerCode, row_tabulate, Row.point, select]

end C1.Laboratory
