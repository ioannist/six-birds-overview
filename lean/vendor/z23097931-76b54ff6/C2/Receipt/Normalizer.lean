import C2.Receipt.Meaning

/-! Proof-level normalization may use classical equality/decisions. The finite
Python normalizer is separately executable on literal records. Neither is an
oracle for physical source truth or arbitrary program correctness. -/
namespace C2.Receipt

inductive Grade where | supported | refuted | missing
 deriving DecidableEq, Repr

 def Truthful (t : Task) (p : Packet) : Prop :=
   ∀ k b,p.evidence k=some b → Enabled t k ∧ (b=true ↔ Meaning t p k)
 def Bound (t : Task) (p : Packet) : Prop := Recorded t p ∧ Truthful t p

 def grade (e : Option Bool) : Grade :=
   match e with | none=>.missing | some true=>.supported | some false=>.refuted

 noncomputable def normalize (t : Task) (p : Packet) : Option (Slot → Grade) := by
   classical
   exact if Bound t p then some (fun k=>grade (p.evidence k)) else none

 theorem C2_T5_normalize_iff (t : Task) (p : Packet) :
    (normalize t p).isSome=true ↔ Bound t p := by
   classical
   simp [normalize]

 theorem C2_T5_grade_supported (t : Task) (p : Packet) (h:Bound t p) (k : Slot) :
    grade (p.evidence k)=.supported ↔ Enabled t k ∧ Meaning t p k ∧ p.evidence k=some true := by
   cases he:p.evidence k with
   | none=>simp [grade,he]
   | some b=>
     cases b
     · simp [grade,he]
     · have ht:=h.2 k true he
       simp [grade,he,ht.1,ht.2.mp rfl]

 theorem C2_T5_grade_refuted (t : Task) (p : Packet) (h:Bound t p) (k : Slot) :
    grade (p.evidence k)=.refuted ↔ Enabled t k ∧ ¬Meaning t p k ∧ p.evidence k=some false := by
   cases he:p.evidence k with
   | none=>simp [grade,he]
   | some b=>
     cases b
     · have ht:=h.2 k false he
       have hn:¬Meaning t p k := by intro hp; have hh:=ht.2.mpr hp; cases hh
       simp [grade,he,ht.1,hn]
     · simp [grade,he]

 theorem grade_missing (p : Packet) (k : Slot) : grade (p.evidence k)=.missing ↔ p.evidence k=none := by
   cases p.evidence k with
   | none=>simp [grade]
   | some b=>cases b <;> simp [grade]

 noncomputable def requested (t : Task) (p : Packet) (ks : List Slot) : Bool := by
   classical
   exact decide (Bound t p ∧ ∀ k,k∈ks → grade (p.evidence k)=.supported)

 theorem C2_T5_requested_grade (t : Task) (p : Packet) (ks : List Slot) :
    requested t p ks=true ↔ Bound t p ∧
      ∀ k,k∈ks → Enabled t k ∧ Meaning t p k ∧ p.evidence k=some true := by
   classical
   simp only [requested,decide_eq_true_eq]
   constructor
   · rintro ⟨h,hk⟩; exact ⟨h,fun k hm=>(C2_T5_grade_supported t p h k).mp (hk k hm)⟩
   · rintro ⟨h,hk⟩; exact ⟨h,fun k hm=>(C2_T5_grade_supported t p h k).mpr (hk k hm)⟩

 noncomputable def residuals (p : Packet) : List Slot := by
   classical
   exact (Finset.univ : Finset Slot).toList.filter (fun k=>decide (grade (p.evidence k)≠.supported))

 theorem C2_T5_residuals (p : Packet) (k : Slot) :
    k∈residuals p ↔ grade (p.evidence k)≠.supported := by
   classical
   simp [residuals]

 def rawPacket (t : Task) : Packet :=
   let r:=actual t
   ⟨r.1,r.2,t.prior++r.2,Resources.spentSum r.2,Resources.supplySum r.2,C2.workSum r.2,fun _=>none⟩

 theorem raw_recorded (t : Task) : Recorded t (rawPacket t) := by
   exact ⟨C2.run_recorded _ _ _,rfl,rfl,rfl,rfl⟩

 noncomputable def produce (t : Task) (available : Slot → Bool) : Packet := by
   classical
   let p:=rawPacket t
   exact {p with evidence:=fun k=>if available k && decide (Enabled t k) then some (decide (Meaning t p k)) else none}

 theorem meanings_ignore_evidence (t : Task) (p : Packet) (e : Slot → Option Bool) (k : Slot) :
    Meaning t {p with evidence:=e} k ↔ Meaning t p k := by cases k <;> rfl

 theorem C2_T5_constructor (t : Task) (available : Slot → Bool) : Bound t (produce t available) := by
   classical
   constructor
   · exact raw_recorded t
   · intro k b h
     simp only [produce] at h ⊢
     split_ifs at h with cond
     · cases h
       have he:Enabled t k := of_decide_eq_true (Bool.and_eq_true_iff.mp cond).2
       exact ⟨he,by simp only [decide_eq_true_eq]; exact (meanings_ignore_evidence _ _ _ _).symm⟩

 theorem C2_T5_forged_false_rejected (t : Task) (p : Packet) (k : Slot)
    (fact:Meaning t p k) (claim:p.evidence k=some false) : ¬Bound t p := by
   intro h
   have bad: false=true := (h.2 k false claim).2.mpr fact
   cases bad

 theorem C2_T5_missing_is_not_failure (p : Packet) (k : Slot) (h:p.evidence k=none) :
    grade (p.evidence k)=.missing ∧ grade (p.evidence k)≠.refuted := by simp [grade,h]

end C2.Receipt
