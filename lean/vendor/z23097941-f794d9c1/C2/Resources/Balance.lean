import C2.Phase3

/-! C2-T4: actual service-credit stock. The forward buffer is a storage
location, not a source or a sink. No claim identifies these quotas with work. -/
namespace C2.Resources
open C1 Execution

def held (s : Live) : Nat := match s.outgoing with
  | none => 0
  | some b => if b.credit then 1 else 0

def stock (s : Live) : Nat := s.stocks.total + held s

def Balanced (s : Live) (r : StepResult) : Prop :=
  stock r.next + r.delta.spent = stock s + r.delta.supplied

def FlowBalanced (s : Live) (r : StepResult) : Prop :=
  held r.next + r.delta.bufferToPlant = held s + r.delta.senderToBuffer

@[simp] theorem held_aged (s : Live) : held (aged s)=held s := by
  unfold held
  change (match s.outgoing.map (fun b=>{b with age:=⟨min 4 (b.age.val+1),by omega⟩}) with
    | none=>0 | some b=>if b.credit then 1 else 0)=_
  cases h:s.outgoing <;> simp [h]
@[simp] theorem stock_aged (s : Live) : stock (aged s)=stock s := by
  change (aged s).stocks.total+held (aged s)=s.stocks.total+held s
  rw [held_aged]
  rfl

theorem stock_fault (s : Live) (f : Option Stop) :
    stock {s with fault := f} = stock s := rfl
theorem held_fault (s : Live) (f : Option Stop) :
    held {s with fault := f} = held s := rfl
theorem stock_gap (s : Live) (g : Bool) :
    stock {s with gap := g} = stock s := rfl
theorem held_gap (s : Live) (g : Bool) :
    held {s with gap := g} = held s := rfl
theorem stock_phase (s : Live) (p : Phase) :
    stock {s with phase := p} = stock s := rfl
theorem held_phase (s : Live) (p : Phase) :
    held {s with phase := p} = held s := rfl
theorem stock_requested (s : Live) (v : Option (Fin 2)) :
    stock {s with requested := v} = stock s := rfl
theorem held_requested (s : Live) (v : Option (Fin 2)) :
    held {s with requested := v} = held s := rfl
theorem stock_incoming (s : Live) (v : Option ReturnSlot) :
    stock {s with incoming := v} = stock s := rfl
theorem held_incoming (s : Live) (v : Option ReturnSlot) :
    held {s with incoming := v} = held s := rfl

theorem pay_stock (s : Live) (b : Stocks) (i : Fin 4) (h:s.stocks.pay i=some b) :
    stock {s with stocks:=b}+1=stock s := by
  have hp:=C2.pay_counts s.stocks b i h
  have hh : held {s with stocks:=b}=held s := rfl
  simp only [stock]; omega

/-- Preparation has already paid its service, and a plant preparation has
already received its buffer credit. Native evaluation cannot undo that debit. -/
def PreparedBalanced (s : Live) (p : Prepared) : Prop :=
  stock p.live+p.cost.spent=stock s+p.cost.supplied ∧
  held p.live+p.cost.bufferToPlant=held s+p.cost.senderToBuffer ∧
  (p.phase=.encode → p.live.outgoing=none) ∧ p.cost.senderToBuffer=0

private def PreparationBalanced (s : Live) : Preparation → Prop
  | .done r => Balanced s r ∧ FlowBalanced s r
  | .call p => PreparedBalanced s p

private theorem PreparationBalanced.changeSource {s a : Live} {q : Preparation}
    (hs : stock a = stock s) (hh : held a = held s)
    (h : PreparationBalanced a q) : PreparationBalanced s q := by
  cases q <;> simp_all [PreparationBalanced, Balanced, FlowBalanced, PreparedBalanced]
  all_goals omega

private theorem PreparationBalanced.pay (s base : Live) (i : Fin 4)
    (k : Live → Preparation)
    (hnone : base.stocks.pay i = none →
      PreparationBalanced s (stop base .insolvent))
    (hsome : ∀ b, base.stocks.pay i = some b →
      PreparationBalanced s (k {base with stocks := b})) :
    PreparationBalanced s (pay base i k) := by
  unfold C2.pay
  split
  · apply hnone
    assumption
  · rename_i b hb
    exact hsome b hb

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
/-- Proof by actual refusal/pay/receive cases, not an assumed conservation flag.
Fin bounds justify every Nat subtraction in the three refill gaps. -/
theorem preparation_balance (c : Config) (s : Live) (m : Move) :
    match prepare c s m with
    | .done r => Balanced s r ∧ FlowBalanced s r
    | .call p => PreparedBalanced s p := by
  generalize ha : aged s = a
  have hstocka : stock a = stock s := by rw [← ha, stock_aged]
  have hhelda : held a = held s := by rw [← ha, held_aged]
  change PreparationBalanced s (prepare c s m)
  unfold prepare
  split
  · simp [PreparationBalanced, Balanced, FlowBalanced]
  · split
    · simp [PreparationBalanced, stop, Balanced, FlowBalanced, stock, held]
    · split
      · simp [PreparationBalanced, stop, Balanced, FlowBalanced, stock, held]
      · dsimp only
        apply PreparationBalanced.changeSource hstocka hhelda
        cases m <;> try simp_all only
        · clear ha hstocka hhelda
          cases a with
          | mk controller plant forward backward last requested pending tag phase gap
              outgoing incoming used stocks fault =>
            cases phase
            case fund =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals try omega
            case encode =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals try omega
            case forward =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals omega
            case plant =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals try omega
            case backward =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals omega
            case ack =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals omega
            case commit =>
              repeat' (first | split | split_ifs)
              all_goals try apply PreparationBalanced.pay
              all_goals simp_all [PreparationBalanced, stop, Balanced, FlowBalanced,
                PreparedBalanced, stock, held, Stocks.total, Stocks.pay, Stocks.get]
              all_goals omega
        · unfold pay
          split
          · simp [PreparationBalanced, stop, Balanced, FlowBalanced, stock, held]
          · rename_i b hb
            have hpay := pay_stock a b 0 hb
            change
              stock ({{a with stocks := b} with gap := true}) + 1 = stock a ∧
              held ({{a with stocks := b} with gap := true}) = held a
            constructor
            · rw [stock_gap, hpay]
            · rw [held_gap]
              rfl

theorem native_keeps_stock (p : Prepared) (v : Native.View)
    (empty:p.phase=.encode → p.live.outgoing=none) :
    stock (finishNative p v).next=stock p.live := by
  cases hu:v.used <;> cases hf:v.fault <;> cases ho:v.output <;>
    cases hp:p.phase <;>
    simp_all [finishNative,stock,held,Stocks.total]
  all_goals try (split_ifs <;> simp_all [stock,held,Stocks.total])
  all_goals cases h:p.live.outgoing <;> simp_all [stock,held,Stocks.total,h]
  all_goals omega

theorem native_keeps_debit (p : Prepared) (v : Native.View) :
    (finishNative p v).delta.spent=p.cost.spent ∧
    (finishNative p v).delta.supplied=p.cost.supplied ∧
    (finishNative p v).delta.bufferToPlant=p.cost.bufferToPlant := by
  cases hu:v.used <;> cases hf:v.fault <;> cases ho:v.output <;>
    cases hp:p.phase <;> simp_all [finishNative]
  all_goals split_ifs <;> simp_all

theorem native_buffer_equation (p : Prepared) (v : Native.View)
    (empty:p.phase=.encode → p.live.outgoing=none) (sent:p.cost.senderToBuffer=0) :
    held (finishNative p v).next = held p.live+(finishNative p v).delta.senderToBuffer := by
  cases hu:v.used <;> cases hf:v.fault <;> cases ho:v.output <;>
    cases hp:p.phase <;> simp_all [finishNative,held]
  all_goals try (split_ifs <;> simp_all [held])
  all_goals cases h:p.live.outgoing <;> simp_all [held,h]

theorem C2_T4_actual_balance (c : Config) (s : Live) (m : Move)
    (t : Nat) (provider : Provider) : Balanced s (stepAt c s m t provider) := by
  have prep:=preparation_balance c s m
  cases hp:prepare c s m with
  | done r =>
    have h:Balanced s r ∧ FlowBalanced s r := by simpa [hp] using prep
    simpa [stepAt,hp] using h.1
  | call p =>
    have h:PreparedBalanced s p := by simpa [hp] using prep
    have hn:=native_keeps_stock p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider)) h.2.2.1
    have hd:=native_keeps_debit p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider))
    simpa [Balanced,stepAt,hp,hn,hd.1,hd.2.1] using h.1

theorem C2_T4_actual_buffer (c : Config) (s : Live) (m : Move)
    (t : Nat) (provider : Provider) : FlowBalanced s (stepAt c s m t provider) := by
  have prep:=preparation_balance c s m
  cases hp:prepare c s m with
  | done r =>
    have h:Balanced s r ∧ FlowBalanced s r := by simpa [hp] using prep
    simpa [stepAt,hp] using h.2
  | call p =>
    have h:PreparedBalanced s p := by simpa [hp] using prep
    have hn:=native_buffer_equation p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider)) h.2.2.1 h.2.2.2
    have hd:=native_keeps_debit p (Native.view (Native.invoke c.native p.live (nativePhase p.phase) p.input t provider))
    simp only [FlowBalanced,stepAt,hp]
    rw [hn,hd.2.2]
    have hh:=h.2.1
    have hz:=h.2.2.2
    omega

def spentSum (es : List Event) := (es.map (fun e=>e.result.delta.spent)).sum
def supplySum (es : List Event) := (es.map (fun e=>e.result.delta.supplied)).sum
def sentSum (es : List Event) := (es.map (fun e=>e.result.delta.senderToBuffer)).sum
def receivedSum (es : List Event) := (es.map (fun e=>e.result.delta.bufferToPlant)).sum

@[simp] theorem spent_append (a b : List Event) : spentSum (a++b)=spentSum a+spentSum b := by simp [spentSum]
@[simp] theorem supply_append (a b : List Event) : supplySum (a++b)=supplySum a+supplySum b := by simp [supplySum]
@[simp] theorem sent_append (a b : List Event) : sentSum (a++b)=sentSum a+sentSum b := by simp [sentSum]
@[simp] theorem received_append (a b : List Event) : receivedSum (a++b)=receivedSum a+receivedSum b := by simp [receivedSum]

theorem advance_balance (c : Config) (s : State) (i : Input) :
    stock (advance c s i).1.live+spentSum (advance c s i).2.toList=
      stock s.live+supplySum (advance c s i).2.toList := by
  have h:=C2_T4_actual_balance c s.live i.move s.tick (fun k _=>i.answers k)
  unfold advance
  split
  · simp [spentSum,supplySum]
  · simpa [spentSum,supplySum,Balanced] using h

theorem advance_buffer (c : Config) (s : State) (i : Input) :
    held (advance c s i).1.live+receivedSum (advance c s i).2.toList=
      held s.live+sentSum (advance c s i).2.toList := by
  have h:=C2_T4_actual_buffer c s.live i.move s.tick (fun k _=>i.answers k)
  unfold advance
  split
  · simp [sentSum,receivedSum]
  · simpa [sentSum,receivedSum,FlowBalanced] using h

theorem C2_T4_telescope (c : Config) (s : State) (is : List Input) :
    stock (run c s is).1.live+spentSum (run c s is).2=
      stock s.live+supplySum (run c s is).2 := by
  induction is generalizing s with
  | nil => simp [run,spentSum,supplySum]
  | cons i is ih =>
    have ha:=advance_balance c s i
    have ht:=ih (advance c s i).1
    simp only [run,spent_append,supply_append]
    omega

theorem C2_T4_buffer_telescope (c : Config) (s : State) (is : List Input) :
    held (run c s is).1.live+receivedSum (run c s is).2=
      held s.live+sentSum (run c s is).2 := by
  induction is generalizing s with
  | nil=>simp [run,sentSum,receivedSum]
  | cons i is ih=>
    have ha:=advance_buffer c s i
    have ht:=ih (advance c s i).1
    simp only [run,sent_append,received_append]
    omega

theorem C2_T4_accumulated_accounts (c : Config) (s : State) (is : List Input) :
    (run c s is).1.spent=s.spent+spentSum (run c s is).2 ∧
    (run c s is).1.supplied=s.supplied+supplySum (run c s is).2 := by
  induction is generalizing s with
  | nil=>simp [run,spentSum,supplySum]
  | cons i is ih=>
    have h:=ih (advance c s i).1
    simp only [run,spent_append,supply_append]
    unfold advance at *
    split at * <;> simp_all [spentSum,supplySum]
    omega

end C2.Resources
