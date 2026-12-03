import C3.Gluing.FiniteCover
import SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction
namespace C3.Gluing.Filler
variable {G F : Type} [Fintype G] [DecidableEq G] [DecidableEq F]

def Complete (cs : List G) : Prop := ∀g,g∈cs
instance (cs : List G) : Decidable (Complete cs) := by unfold Complete; infer_instance

def «matches» (R : G → F) (a : F) (cs : List G) : List G :=
  cs.filter (fun g => decide (R g=a))

theorem mem_matches (R : G → F) (a : F) (cs : List G) (g:G) :
    g∈«matches» R a cs ↔ g∈cs ∧ R g=a := by simp [«matches»]

inductive Verdict (G : Type) where
 | inconsistent | nonGlobal | exact (g:G) | ambiguous (g h:G) | witness (g:G) | unknown
 deriving DecidableEq

def Valid (compatible : F → Prop) (R : G → F) (a : F) (cs : List G) : Verdict G → Prop
 | .inconsistent => ¬compatible a
 | .nonGlobal => compatible a ∧ Complete cs ∧ ¬∃g,R g=a
 | .exact g => compatible a ∧ Complete cs ∧ R g=a ∧ ∀h,R h=a → h=g
 | .ambiguous g h => compatible a ∧ g∈cs ∧ h∈cs ∧ R g=a ∧ R h=a ∧ g≠h
 | .witness g => compatible a ∧ ¬Complete cs ∧ g∈cs ∧ R g=a
 | .unknown => compatible a ∧ ¬Complete cs ∧ ∀g∈cs,R g≠a

noncomputable def check (compatible:F→Prop) (R:G→F) (a:F) (cs:List G) (v:Verdict G) : Bool :=
  by classical exact decide (cs.Nodup ∧ Valid compatible R a cs v)

theorem C3_T2_filler_checker (compatible:F→Prop) (R:G→F) (a:F) (cs:List G) (v:Verdict G) :
    check compatible R a cs v=true ↔ cs.Nodup ∧ Valid compatible R a cs v := by
  classical
  simp [check]

def classify (compatible:F→Bool) (R:G→F) (a:F) (cs:List G) : Verdict G :=
  if compatible a then
    match «matches» R a cs with
    | [] => if Complete cs then .nonGlobal else .unknown
    | [g] => if Complete cs then .exact g else .witness g
    | g::h::_ => .ambiguous g h
  else .inconsistent

theorem C3_T2_filler_constructed (compatible:F→Bool) (R:G→F) (a:F)
    (cs:List G) (nd:cs.Nodup) : Valid (fun f=>compatible f=true) R a cs (classify compatible R a cs) := by
  classical
  by_cases hc:compatible a=true
  · unfold classify
    rw [hc]
    cases hm:«matches» R a cs with
    | nil =>
      simp only [Bool.true_eq, ite_true]
      have none : ∀g∈cs,R g≠a := by
        intro g hg he
        have hmem := (mem_matches R a cs g).mpr ⟨hg,he⟩
        simpa [hm] using hmem
      by_cases full:Complete cs
      · rw [if_pos full]
        change compatible a=true ∧ Complete cs ∧ ¬∃g,R g=a
        exact ⟨hc,full,by rintro ⟨g,hg⟩; exact none g (full g) hg⟩
      · rw [if_neg full]
        change compatible a=true ∧ ¬Complete cs ∧ ∀g∈cs,R g≠a
        exact ⟨hc,full,none⟩
    | cons g tail =>
      have hg : g∈cs ∧ R g=a := (mem_matches R a cs g).mp (by simp [hm])
      cases tail with
      | nil =>
        simp only [Bool.true_eq, ite_true]
        by_cases full:Complete cs
        · rw [if_pos full]
          change compatible a=true ∧ Complete cs ∧ R g=a ∧ ∀t,R t=a→t=g
          refine ⟨hc,full,hg.2,?_⟩
          intro t ht
          have hh := (mem_matches R a cs t).mpr ⟨full t,ht⟩
          simpa [hm] using hh
        · rw [if_neg full]
          change compatible a=true ∧ ¬Complete cs ∧ g∈cs ∧ R g=a
          exact ⟨hc,full,hg.1,hg.2⟩
      | cons h rest =>
        simp only [Bool.true_eq, ite_true]
        have hh : h∈cs ∧ R h=a := (mem_matches R a cs h).mp (by simp [hm])
        have hn : (g::h::rest).Nodup := by
          rw [←hm]; exact nd.filter _
        have ne:g≠h := by intro he; subst h; simp at hn
        exact ⟨hc,hg.1,hh.1,hg.2,hh.2,ne⟩
  · simp [classify,hc,Valid]

theorem C3_T2_covered_F4 (compatible:F→Prop) (R:G→F)
    (respect:∀g,compatible (R g)) (a:F) (cs:List G) (full:Complete cs)
    (v:Verdict G) (h:Valid compatible R a cs v) :
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.ExactlyOneStatus compatible R a :=
  (SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.local_global_obstruction_normal_form compatible R respect a).2

/-- Projection coverage concerns every requested value, not one filler. -/
def Covers {V:Type} (r:G→V) (required:Set V) : Prop :=
  ∀v∈required,∃g,r g=v

theorem C3_T2_parent_coverage {V:Type} (r:G→V) (required:Set V) :
    Covers r required ↔ required ⊆ Set.range r := by rfl

theorem C3_T2_missing_parent {V:Type} (r:G→V) (required:Set V) (v:V)
    (hv:v∈required) (none:∀g,r g≠v) : ¬Covers r required := by
  intro h; obtain ⟨g,hg⟩:=h v hv; exact none g hg


theorem C3_T2_classification_has_F4_meaning (compatible:F→Prop) (R:G→F)
    (a:F) (cs:List G) (full:Complete cs) (v:Verdict G)
    (h:Valid compatible R a cs v) :
    ∃status,SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds compatible R a status := by
  cases v with
  | inconsistent=>exact ⟨.overlapInconsistent,h⟩
  | nonGlobal=>exact ⟨.compatibleNonGlobal,h.1,h.2.2⟩
  | exact g=>exact ⟨.globalExact,g,h.2.2.1,h.2.2.2⟩
  | ambiguous g k=>exact ⟨.globalAmbiguous,g,k,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  | witness g=>exact False.elim (h.2.1 full)
  | unknown=>exact False.elim (h.2.1 full)

def equalBits (p:Bool×Bool) : Bool := decide (p.1=p.2)
def zeroRestriction (_:Fin 1) : Bool×Bool := (false,false)
def duplicateRestriction (_:Fin 2) : Bool×Bool := (false,false)

theorem C3_T2_four_constructed_statuses :
    classify equalBits zeroRestriction (false,true) [0]=.inconsistent ∧
    classify equalBits zeroRestriction (true,true) [0]=.nonGlobal ∧
    classify equalBits duplicateRestriction (false,false) [0,1]=.ambiguous 0 1 ∧
    classify equalBits zeroRestriction (false,false) [0]=.exact 0 := by decide

theorem C3_T2_partial_search_is_not_uniqueness :
    classify equalBits duplicateRestriction (false,false) [0]=.witness 0 ∧
    classify equalBits duplicateRestriction (false,false) []=.unknown := by decide

end C3.Gluing.Filler
