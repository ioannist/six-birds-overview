import C3.Boundary.Recovery

/-! Fixed actor/audit projections of nineteen named coordinates. No patch is a
whole-state identifier. The proof concerns representation only; constituent
execution permission and general gluing are separate phase obligations. -/
namespace C3.Boundary.Views
abbrev Fields := Fin 19 → Nat
abbrev Bundle := Fin 5 → List Nat

def columns : Fin 5 → List (Fin 19)
 | 0=>[0,4,5,6,7,8,9,10,14,18]
 | 1=>[2,6,8,9,11,13,15,18]
 | 2=>[1,8,9,11,12,13,16,18]
 | 3=>[3,7,8,9,12,13,17,18]
 | 4=>[9,10,11,12,13,14,15,16,17,18]

def origin (j : Fin 19) : Fin 5 × Nat :=
 match j.val with
 | 0=>(0,0) | 1=>(2,0) | 2=>(1,0) | 3=>(3,0) | 4=>(0,1)
 | 5=>(0,2) | 6=>(0,3) | 7=>(0,4) | 8=>(0,5) | 9=>(0,6)
 | 10=>(0,7) | 11=>(1,4) | 12=>(2,4) | 13=>(1,5)
 | 14=>(0,8) | 15=>(1,6) | 16=>(2,6) | 17=>(3,6) | _=>(0,9)

def radix (j : Fin 19) : Nat :=
 match j.val with
 | 0=>9 | 1=>5 | 2=>2 | 3=>2 | 4=>1 | 5=>3 | 6=>3 | 7=>3
 | 8=>2 | 9=>7 | 10=>2 | 11=>81 | 12=>41 | 13=>5 | 14=>14
 | 15=>2 | 16=>2 | 17=>2 | _=>111

def InBounds (d:Fields) : Prop := ∀j,d j<radix j
instance (d:Fields) : Decidable (InBounds d) := by unfold InBounds; infer_instance

def split (d:Fields) : Bundle := fun i=>(columns i).map d

def rawDecode (b:Bundle) : Fields := fun j=>
  ((b (origin j).1)[(origin j).2]?).getD 0

def decode (b:Bundle) : Option Fields :=
  let d:=rawDecode b
  if split d=b ∧ InBounds d then some d else none

theorem C3_T1_view_roundtrip (d:Fields) : rawDecode (split d)=d := by
  funext j
  fin_cases j <;> rfl

theorem C3_T1_view_injective : Function.Injective split := by
  intro a b h
  have he:=congrArg rawDecode h
  simpa only [C3_T1_view_roundtrip] using he

theorem C3_T1_view_recovery (j:Fin 19) :
    C3.Boundary.Recovers split (fun d=>d j) :=
  C3.Boundary.C3_T1_injective_retains split _ C3_T1_view_injective

theorem C3_T1_decode_encoded (d:Fields) (h:InBounds d) : decode (split d)=some d := by
  simp [decode,C3_T1_view_roundtrip,h]

theorem C3_T1_decoder_exact (b:Bundle) (d:Fields) :
    decode b=some d ↔ split d=b ∧ InBounds d := by
  constructor
  · intro h
    change (if split (rawDecode b)=b ∧ InBounds (rawDecode b)
      then some (rawDecode b) else none)=some d at h
    by_cases he : split (rawDecode b)=b ∧ InBounds (rawDecode b)
    · rw [if_pos he] at h
      cases h
      exact he
    · rw [if_neg he] at h
      contradiction
  · rintro ⟨rfl,hd⟩
    exact C3_T1_decode_encoded d hd

theorem C3_T1_inconsistent_views_refused (b:Bundle)
    (h:∀d,split d≠b) : decode b=none := by
  change (if split (rawDecode b)=b ∧ InBounds (rawDecode b)
    then some (rawDecode b) else none)=none
  rw [if_neg]
  rintro ⟨hs, _⟩
  exact h _ hs

/-- This dashboard is an explicitly smaller public observation of the interior. -/
def dashboard (d:Fields) : Nat := d 5

theorem C3_T1_dashboard_from_interior (d:Fields) :
    dashboard (rawDecode (split d))=dashboard d := by rw [C3_T1_view_roundtrip]

theorem C3_T1_each_patch_is_proper : ∀i:Fin 5,∃j:Fin 19,j∉columns i := by decide

theorem C3_T1_all_coordinates_covered : ∀j:Fin 19,∃i:Fin 5,j∈columns i := by decide

theorem C3_T1_patch_cells : ((List.finRange 5).map (fun i=>(columns i).length)).sum=44 := by decide
end C3.Boundary.Views
