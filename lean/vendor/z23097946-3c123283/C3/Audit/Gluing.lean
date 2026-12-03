import Mathlib
/-! C3-T5: finite, possibly partial books. Equality of occurrences is an input
identifier, not equality of payload, price or reusable protocol tag. -/
namespace C3.Audit
abbrev Book (V : Type*) := List (Nat × V)

def lookup {V : Type*} : Book V → Nat → Option V
 | [],_ => none
 | (k,v)::xs,j => if k=j then some v else lookup xs j

theorem lookup_mem {V : Type*} (xs : Book V) (k : Nat) (v : V)
 (h : lookup xs k=some v) : (k,v)∈xs := by
 induction xs with
 | nil => simp [lookup] at h
 | cons a xs ih =>
   rcases a with ⟨j,w⟩
   by_cases e:j=k
   · subst j
     have hv:w=v := by simpa [lookup] using h
     subst w; simp
   · have ht:lookup xs k=some v := by simpa [lookup,e] using h
     exact List.mem_cons_of_mem _ (ih ht)

def Flat {V : Type*} (bs : List (Book V)) := bs.flatten

def Within {V : Type*} (n : Nat) (bs : List (Book V)) : Prop :=
 ∀a∈Flat bs,a.1<n

def Coherent {V : Type*} (bs : List (Book V)) : Prop :=
 ∀a∈Flat bs,lookup (Flat bs) a.1=some a.2

def Covered {V : Type*} (n : Nat) (bs : List (Book V)) : Prop :=
 ∀i:Fin n,(lookup (Flat bs) i.val).isSome=true

def Matches {V : Type*} (n : Nat) (bs : List (Book V)) (g : Fin n→V) : Prop :=
 ∀i:Fin n,∀v,(i.val,v)∈Flat bs → g i=v

instance {V : Type*} [DecidableEq V] (n) (bs : List (Book V)) : Decidable (Within n bs) := by unfold Within; infer_instance
instance {V : Type*} [DecidableEq V] (bs : List (Book V)) : Decidable (Coherent bs) := by unfold Coherent; infer_instance
instance {V : Type*} [DecidableEq V] (n) (bs : List (Book V)) : Decidable (Covered n bs) := by unfold Covered; infer_instance

/-- Actual first-occurrence selection, with no default off-image value. -/
def assemble {V : Type*} [DecidableEq V] (n : Nat) (bs : List (Book V)) : Option (Fin n→V) :=
 if h:Within n bs ∧ Coherent bs ∧ Covered n bs then
   some (fun i => (lookup (Flat bs) i.val).get (h.2.2 i))
 else none

theorem C3_T5_union_sound {V : Type*} [DecidableEq V] (n) (bs : List (Book V))
 (g : Fin n→V) (h:assemble n bs=some g) : Within n bs ∧ Covered n bs ∧ Matches n bs g := by
 unfold assemble at h
 split at h
 · rename_i hs
   have hg:(fun i:Fin n => (lookup (Flat bs) i.val).get (hs.2.2 i))=g := Option.some.inj h
   refine ⟨hs.1,hs.2.2,?_⟩
   intro i v hm
   have he:=hs.2.1 (i.val,v) hm
   rw [←hg]
   simp [he]
 · contradiction

theorem C3_T5_union_complete {V : Type*} [DecidableEq V] (n) (bs : List (Book V))
 (h:Within n bs ∧ Coherent bs ∧ Covered n bs) : ∃g,assemble n bs=some g := by
 refine ⟨fun i => (lookup (Flat bs) i.val).get (h.2.2 i), ?_⟩
 simp [assemble, h]

theorem C3_T5_unique_reconstruction {V : Type*} (n) (bs : List (Book V))
 (hc:Covered n bs) (g h:Fin n→V) (hg:Matches n bs g) (hh:Matches n bs h) : g=h := by
 funext i
 cases he:lookup (Flat bs) i.val with
 | none => have bad:=hc i; simp [he] at bad
 | some v =>
   have mem:=lookup_mem (Flat bs) i.val v he
   exact (hg i v mem).trans (hh i v mem).symm

theorem C3_T5_conflict_obstructs {V : Type*} (n) (bs : List (Book V))
 (i:Fin n) (v w:V) (hv:(i.val,v)∈Flat bs) (hw:(i.val,w)∈Flat bs) (hne:v≠w) :
 ¬∃g:Fin n→V,Matches n bs g := by
 rintro ⟨g,hg⟩
 exact hne ((hg i v hv).symm.trans (hg i w hw))

/-- The canonical finite books really restrict a supplied global object. -/
def restrict {V : Type*} (n) (g:Fin n→V) (ks:List (Fin n)) : Book V := ks.map (fun k=>(k.val,g k))

theorem C3_T5_restrict_preserves {V : Type*} (n) (g:Fin n→V) (ks:List (Fin n))
 (i:Fin n) (v:V) (h:(i.val,v)∈restrict n g ks) : g i=v := by
 obtain ⟨j,hj,eq⟩:=List.mem_map.mp h
 have e:j=i := Fin.ext (congrArg Prod.fst eq)
 simpa [e] using congrArg Prod.snd eq

/-- Any complete agreeing family factors through its unique assembled value.
This is a reconstruction property, not physical global execution. -/
theorem C3_T5_mediating_unique {V Z : Type*} [DecidableEq V] (n) (bs:Z→List (Book V))
 (g h:Z→Fin n→V) (hc:∀z,Covered n (bs z))
 (hg:∀z,Matches n (bs z) (g z)) (hh:∀z,Matches n (bs z) (h z)) : g=h := by
 funext z
 exact C3_T5_unique_reconstruction n (bs z) (hc z) (g z) (h z) (hg z) (hh z)

/-- Finite raw checker has independently specified content and coverage. -/
def check {V : Type*} [DecidableEq V] (n : Nat) (bs:List (Book V)) (gs:List V) : Bool :=
 decide (gs.length=n ∧ Within n bs ∧ Coherent bs ∧
   ∀i:Fin n,lookup (Flat bs) i.val=gs[i.val]?)

def Valid {V : Type*} (n : Nat) (bs:List (Book V)) (gs:List V) : Prop :=
 gs.length=n ∧ Within n bs ∧ Coherent bs ∧ ∀i:Fin n,lookup (Flat bs) i.val=gs[i.val]?

theorem C3_T5_atom_check_iff {V : Type*} [DecidableEq V] (n) (bs:List (Book V)) (gs:List V) :
 check n bs gs=true ↔ Valid n bs gs := by simp [check,Valid]
end C3.Audit
