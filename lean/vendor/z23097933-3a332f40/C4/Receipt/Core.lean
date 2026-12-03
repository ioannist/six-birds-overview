import C4.Audit.Cells

/-! Status is computed AFTER independent raw meanings. Missing evidence is
neither a refutation nor a positive result. A same-subject object, not a name
string, is carried by the certificate. -/
namespace C4.Receipt
inductive Grade where
 | supported | refuted | missing
 deriving DecidableEq,Repr

def grade : Option Bool→Grade
 | none=>.missing | some true=>.supported | some false=>.refuted

def Holds : Option Bool→Grade→Prop
 | none,.missing=>True
 | some true,.supported=>True
 | some false,.refuted=>True
 | _,_=>False

 theorem C4_T5_normalize (raw:Option Bool) : Holds raw (grade raw) := by
  cases raw with
  | none=>trivial
  | some b=>cases b <;> trivial

 theorem C4_T5_grade_iff (raw:Option Bool) (g:Grade) :
    grade raw=g ↔ Holds raw g := by
  cases raw with
  | none=>cases g <;> simp [grade,Holds]
  | some b=>cases b <;> cases g <;> simp [grade,Holds]

 theorem C4_T5_positive_requires_evidence (raw:Option Bool)
    (h:Holds raw .supported) : raw=some true := by
  cases raw with
  | none=>cases h
  | some b=>cases b <;> simp_all [Holds]

 theorem C4_T5_negative_requires_evidence (raw:Option Bool)
    (h:Holds raw .refuted) : raw=some false := by
  cases raw with
  | none=>cases h
  | some b=>cases b <;> simp_all [Holds]

structure Packet (Subject Evidence : Type) (I:Type) where
 subject : Subject
 evidence : Evidence
 grades : I→Grade

 def normalize {S E I:Type} (meaning:S→E→I→Option Bool) (s:S) (e:E) : Packet S E I :=
 ⟨s,e,fun i=>grade (meaning s e i)⟩

 def Correct {S E I:Type} (meaning:S→E→I→Option Bool) (s:S) (e:E) (p:Packet S E I) : Prop :=
 p.subject=s ∧ p.evidence=e ∧ ∀ i,Holds (meaning s e i) (p.grades i)

 theorem C4_T5_same_subject_normalization {S E I:Type}
    (meaning:S→E→I→Option Bool) (s:S) (e:E) :
    Correct meaning s e (normalize meaning s e) :=
 ⟨rfl,rfl,fun i=>C4_T5_normalize (meaning s e i)⟩

 theorem C4_T5_foreign_subject_rejected {S E I:Type}
    (meaning:S→E→I→Option Bool) (s t:S) (e:E) (p:Packet S E I)
    (h:Correct meaning s e p) (hne:t≠s) : ¬ Correct meaning t e p := by
  intro ht
  exact hne (ht.1.symm.trans h.1)

 theorem C4_T5_false_positive_rejected {S E I:Type}
    (meaning:S→E→I→Option Bool) (s:S) (e:E) (p:Packet S E I) (i:I)
    (raw:meaning s e i=some false) (g:p.grades i=.supported) : ¬ Correct meaning s e p := by
  intro h
  simpa [raw,g,Holds] using h.2.2 i

 theorem C4_T5_false_negative_rejected {S E I:Type}
    (meaning:S→E→I→Option Bool) (s:S) (e:E) (p:Packet S E I) (i:I)
    (raw:meaning s e i=some true) (g:p.grades i=.refuted) : ¬ Correct meaning s e p := by
  intro h
  simpa [raw,g,Holds] using h.2.2 i

 theorem C4_T5_missing_not_negative : ¬ Holds none .refuted := by simp [Holds]
 theorem C4_T5_missing_not_positive : ¬ Holds none .supported := by simp [Holds]
end C4.Receipt
