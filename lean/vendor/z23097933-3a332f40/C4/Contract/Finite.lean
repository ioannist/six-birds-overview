import C4.Contract.Replacement
namespace C4.Contract.Finite

structure Effect where
 state : Nat
 value : Nat
 fault : Nat
 work : Nat
 deriving DecidableEq,Repr

structure Machine where
 states : Nat
 actions : Nat
 values : Nat
 rows : List (Option (List (Effect × Rat)))
 initial : List Nat
 deriving DecidableEq,Repr

def Machine.row (m : Machine) (s a : Nat) : Option (List (Effect × Rat)) :=
  (m.rows[s*m.actions+a]?).join

def behavior (m : Machine) (s a : Nat) (e : Effect) : Prop :=
  ∃ row,m.row s a=some row ∧ ∃ w,(e,w)∈row ∧ 0<w

structure Data where
 old : Machine
 new : Machine
 inputs : List Nat
 observations : List Nat
 relation : List (Nat × Nat)
 promised : List Bool
 post : List (List Nat)
 workBound : Nat
 extraWork : Nat
 deriving DecidableEq,Repr

def Data.promise (d : Data) (s a : Nat) : Prop := d.promised[s*d.old.actions+a]?=some true

def Data.matches (d : Data) (o n : Effect) : Prop :=
 (o.state,n.state)∈d.relation ∧ d.observations[n.value]?=some o.value ∧
 o.fault=n.fault ∧ n.work≤o.work+d.extraWork

instance (d : Data) (s a : Nat) : Decidable (d.promise s a) := by unfold Data.promise;infer_instance
instance (d : Data) (o n : Effect) : Decidable (d.matches o n) := by unfold Data.matches;infer_instance

def matchExists (d : Data) (oldRow : List (Effect × Rat)) (e : Effect) : Bool :=
  oldRow.any (fun p => decide (0<p.2 ∧ d.matches p.1 e))

def pairGate (d : Data) (s t a : Nat) : Bool :=
  if d.promise s a then
    match d.inputs[a]?,d.old.row s a with
    | some b,some oldRow => match d.new.row t b with
      | some newRow => decide (newRow≠[]) && newRow.all (fun p => decide (0<p.2) && matchExists d oldRow p.1)
      | none => false
    | _,_ => false
  else true

def replacementCheck (d : Data) : Bool :=
  d.new.initial.all (fun t => d.old.initial.any (fun s => decide ((s,t)∈d.relation))) &&
  d.relation.all (fun st => (List.range d.old.actions).all (fun a => pairGate d st.1 st.2 a))

theorem C4_T2_pairGate_backward (d : Data) (s t a : Nat)
    (h : pairGate d s t a=true) (hp : d.promise s a) :
    ∃ b oldRow newRow,d.inputs[a]?=some b ∧ d.old.row s a=some oldRow ∧
      d.new.row t b=some newRow ∧ newRow≠[] ∧
      ∀ e w,(e,w)∈newRow → ∃ o v,(o,v)∈oldRow ∧ 0<v ∧ d.matches o e := by
  unfold pairGate at h
  simp only [hp,ite_true] at h
  cases hi:d.inputs[a]? with
  | none => simp [hi] at h
  | some b =>
    cases ho:d.old.row s a with
    | none => simp [hi,ho] at h
    | some oldRow =>
      cases hn:d.new.row t b with
      | none => simp [hi,ho,hn] at h
      | some newRow =>
        have facts : newRow≠[] ∧ ∀ p∈newRow,0<p.2 ∧
          ∃ q∈oldRow,0<q.2 ∧ d.matches q.1 p.1 := by
          simpa [hi,ho,hn,matchExists,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] using h
        refine ⟨b,oldRow,newRow,rfl,rfl,hn,facts.1,?_⟩
        intro e w he
        obtain ⟨⟨o,v⟩,hm,hv,hr⟩:=(facts.2 (e,w) he).2
        exact ⟨o,v,hm,hv,hr⟩

theorem C4_T2_literal_initial_relation (d : Data) (h : replacementCheck d=true) :
    ∀ t∈d.new.initial,∃ s∈d.old.initial,(s,t)∈d.relation := by
  have parts :
      d.new.initial.all (fun t => d.old.initial.any (fun s => decide ((s,t)∈d.relation)))=true ∧
      d.relation.all (fun st => (List.range d.old.actions).all (fun a => pairGate d st.1 st.2 a))=true := by
    simpa [replacementCheck, Bool.and_eq_true] using h
  have ht := parts.1
  simpa [List.all_eq_true,List.any_eq_true] using ht

theorem C4_T2_literal_all_new (d : Data) (h : replacementCheck d=true)
    (s t a : Nat) (hr : (s,t)∈d.relation) (ha : a<d.old.actions) (hp : d.promise s a) :
    ∃ b oldRow newRow,d.inputs[a]?=some b ∧ d.old.row s a=some oldRow ∧
      d.new.row t b=some newRow ∧ newRow≠[] ∧
      ∀ e w,(e,w)∈newRow → ∃ o v,(o,v)∈oldRow ∧ 0<v ∧ d.matches o e := by
  have parts :
      d.new.initial.all (fun t => d.old.initial.any (fun s => decide ((s,t)∈d.relation)))=true ∧
      d.relation.all (fun st => (List.range d.old.actions).all (fun a => pairGate d st.1 st.2 a))=true := by
    simpa [replacementCheck, Bool.and_eq_true] using h
  have allp:=List.all_eq_true.mp parts.2
  have gate:=List.all_eq_true.mp (allp (s,t) hr) a (List.mem_range.mpr ha)
  exact C4_T2_pairGate_backward d s t a gate hp

def oldCheck (d : Data) : Bool :=
 (List.range d.old.states).all (fun s => (List.range d.old.actions).all (fun a =>
   if d.promise s a then match d.old.row s a,d.post[s*d.old.actions+a]? with
    | some row,some good => decide (row≠[]) && row.all (fun p => decide (0<p.2 ∧ p.1.fault=0 ∧ p.1.value∈good ∧ p.1.work≤d.workBound))
    | _,_ => false
   else true))

def contractCheck (d : Data) : Bool := oldCheck d && replacementCheck d

theorem C4_T2_literal_contract_gates (d : Data) (h : contractCheck d=true) :
    oldCheck d=true ∧ replacementCheck d=true := by
  simpa [contractCheck, Bool.and_eq_true] using h

/-- Each matched new result inherits the protected old output, absence of
fault, and the declared *additional* per-step work allowance. -/
theorem C4_T2_matched_guarantee (d : Data) (o n : Effect) (good : List Nat)
    (old : o.fault=0 ∧ o.value∈good ∧ o.work≤d.workBound)
    (matched : d.matches o n) :
    n.fault=0 ∧ (∃ v,d.observations[n.value]?=some v ∧ v∈good) ∧
    n.work≤d.workBound+d.extraWork := by
  rcases matched with ⟨hr,hv,hf,hw⟩
  refine ⟨hf.symm.trans old.1,⟨o.value,hv,old.2.1⟩,?_⟩
  omega

theorem C4_T2_old_gate_meaning (d : Data) (h : oldCheck d=true)
    (s a : Nat) (hs : s<d.old.states) (ha : a<d.old.actions) (hp : d.promise s a) :
    ∃ row good,d.old.row s a=some row ∧ d.post[s*d.old.actions+a]?=some good ∧
      row≠[] ∧ ∀ e w,(e,w)∈row → 0<w ∧ e.fault=0 ∧ e.value∈good ∧ e.work≤d.workBound := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp h s (List.mem_range.mpr hs)) a (List.mem_range.mpr ha)
  simp only [hp,ite_true] at hh
  cases hr:d.old.row s a with
  | none => simp [hr] at hh
  | some row =>
    cases hg:d.post[s*d.old.actions+a]? with
    | none => simp [hr,hg] at hh
    | some good =>
      have facts : row≠[] ∧ ∀ p∈row,0<p.2 ∧ p.1.fault=0 ∧ p.1.value∈good ∧ p.1.work≤d.workBound := by
        simpa [hr,hg,Bool.and_eq_true,List.all_eq_true] using hh
      exact ⟨row,good,rfl,rfl,facts.1,fun e w he=>facts.2 (e,w) he⟩

/-- The concrete finite checker really joins its two independent conditions. -/
theorem C4_T2_finite_preservation (d : Data) (h : contractCheck d=true)
    (s t a : Nat) (hs : s<d.old.states) (ha : a<d.old.actions)
    (hr : (s,t)∈d.relation) (hp : d.promise s a) :
    ∃ b newRow good,d.inputs[a]?=some b ∧ d.new.row t b=some newRow ∧
      d.post[s*d.old.actions+a]?=some good ∧ newRow≠[] ∧
      ∀ e w,(e,w)∈newRow → e.fault=0 ∧
        (∃ v,d.observations[e.value]?=some v ∧ v∈good) ∧ e.work≤d.workBound+d.extraWork := by
  obtain ⟨h0,h1⟩:=C4_T2_literal_contract_gates d h
  obtain ⟨oldRow,good,ho,hg,hne,hpost⟩:=C4_T2_old_gate_meaning d h0 s a hs ha hp
  obtain ⟨b,row0,newRow,hi,ho',hn,hnne,hback⟩:=C4_T2_literal_all_new d h1 s t a hr ha hp
  have he : row0=oldRow := Option.some.inj (ho'.symm.trans ho)
  subst row0
  refine ⟨b,newRow,good,hi,hn,hg,hnne,?_⟩
  intro e w hw
  obtain ⟨o,v,hov,hv,hm⟩:=hback e w hw
  exact C4_T2_matched_guarantee d o e good (hpost o v hov).2 hm


def Machine.valid (m : Machine) : Bool :=
 decide (0<Machine.states m ∧ 0<Machine.actions m ∧ 0<Machine.values m ∧
    m.rows.length=Machine.states m*Machine.actions m ∧ m.initial≠[] ∧ m.initial.Nodup) &&
 m.initial.all (fun s=>decide (s<Machine.states m)) && m.rows.all (fun row=>match row with
 | none=>true
 | some r=>decide (r≠[]) && r.all (fun p=>decide (p.1.state<Machine.states m ∧
      p.1.value<Machine.values m ∧ 0<p.2)) &&
   decide ((r.map Prod.snd).sum=1))

def Data.valid (d : Data) : Bool :=
 d.old.valid && d.new.valid &&
 decide (d.inputs.length=d.old.actions ∧ d.observations.length=d.new.values ∧
  d.promised.length=d.old.states*d.old.actions ∧ d.post.length=d.old.states*d.old.actions ∧ d.relation.Nodup) &&
 d.inputs.all (fun a=>decide (a<d.new.actions)) &&
 d.observations.all (fun a=>decide (a<d.old.values)) &&
 d.relation.all (fun st=>decide (st.1<d.old.states ∧ st.2<d.new.states)) &&
 d.post.all (fun vs=>vs.all (fun v=>decide (v<d.old.values)))

def PairMeaning (d : Data) (s t a : Nat) : Prop :=
 d.promise s a → ∃ b oldRow newRow,d.inputs[a]?=some b ∧ d.old.row s a=some oldRow ∧
 d.new.row t b=some newRow ∧ newRow≠[] ∧ ∀ p∈newRow,0<p.2 ∧
 ∃ q∈oldRow,0<q.2 ∧ d.matches q.1 p.1

theorem C4_T2_pair_checker_iff (d : Data) (s t a : Nat) :
 pairGate d s t a=true ↔ PairMeaning d s t a := by
 by_cases hp:d.promise s a
 · cases hi:d.inputs[a]? <;> cases ho:d.old.row s a
   · simp [pairGate,PairMeaning,hp,hi,ho]
   · simp [pairGate,PairMeaning,hp,hi,ho]
   · simp [pairGate,PairMeaning,hp,hi,ho]
   · rename_i b oldRow
     cases hn:d.new.row t b <;>
       simp [pairGate,PairMeaning,hp,hi,ho,hn,matchExists,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
 · simp [pairGate,PairMeaning,hp]

def BackwardMeaning (d : Data) : Prop :=
 (∀ t∈d.new.initial,∃ s∈d.old.initial,(s,t)∈d.relation) ∧
 ∀ st∈d.relation,∀ a∈List.range d.old.actions,PairMeaning d st.1 st.2 a

theorem C4_T2_backward_checker_iff (d : Data) :
 replacementCheck d=true ↔ BackwardMeaning d := by
 simp [replacementCheck,BackwardMeaning,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,C4_T2_pair_checker_iff]

end C4.Contract.Finite
