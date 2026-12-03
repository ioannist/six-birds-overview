import C2.Control.Deletion
import C2.Control.Laboratory

/-! Finite separating constructions for the declared policy and support scopes.
The pair-of-plants code invokes the inherited C1 plant operation; the surrounding
calibration has no service-credit coordinates and is not an added network edge. -/
namespace C2.Control.Controls
open C1 C1.FiniteLaw

 def hiddenNext (action : Bool) (s : Fin 3) : Fin 3 :=
   if s=0 then (if action then 2 else 0)
   else if s=1 then (if action then 1 else 2) else 2
 def hiddenSystem (action : Bool) : System (Fin 3) (Fin 1) where
   states:=TypedWhy.finCarrier 3
   safe:=fun s=>decide (s<2)
   moves:=fun _=>[0]
   post:=fun s _=>[hiddenNext action s]

 theorem C2_T3_hidden_kernels :
   kernel (hiddenSystem false) 0=true ∧ kernel (hiddenSystem false) 1=false ∧
   kernel (hiddenSystem true) 0=false ∧ kernel (hiddenSystem true) 1=true := by decide

 theorem C2_T3_policy_union_failure :
   (∀ s:Fin 2,∃ a:Bool,kernel (hiddenSystem a) ⟨s.val,by omega⟩=true) ∧
   ¬∃ a:Bool,∀ s:Fin 2,kernel (hiddenSystem a) ⟨s.val,by omega⟩=true := by decide

 theorem C2_T3_full_information_choice :
    ∃ policy:Fin 2→Bool,∀ s:Fin 2,
      hiddenNext (policy s) ⟨s.val,by omega⟩=⟨s.val,by omega⟩ := by
   refine ⟨fun s=>decide (s=1),?_⟩
   intro s; fin_cases s <;> decide

/-- The policy has one shared probability row at the Unit observation. -/
 def publicMass (p0 : Rat) (a : Bool) : Rat := if a then 1-p0 else p0
 def PublicSupportSafe (p0 : Rat) (hidden : Bool) : Prop :=
   ∀ a:Bool,0<publicMass p0 a → a=hidden

 theorem C2_T3_random_public_not_support_safe (p0 : Rat)
    (lo:0≤p0) (hi:p0≤1) :
    ¬ (PublicSupportSafe p0 false ∧ PublicSupportSafe p0 true) := by
   rintro ⟨hfalse,htrue⟩
   have hz:p0=0 := by
     by_contra hn
     have hp:0<p0 := lt_of_le_of_ne lo (Ne.symm hn)
     have bad:=htrue false (by simpa [publicMass] using hp)
     cases bad
   have bad:=hfalse true (by simp [publicMass,hz])
   cases bad

 def nativePlant (s : Fin 4) (a : Fin 2) (t : Fin 4) : C2.Native.View :=
   C2.Native.view (C2.Native.invoke (Laboratory.canonical C2.complement).native
      (Laboratory.shell 0 s) .plant a 0 (fun _ _=>some t.val))
 def nativeResult (s : Fin 4) (a : Fin 2) (t : Fin 4) : Fin 4 :=
    (nativePlant s a t).plant.getD s
 def plantSafe (required : Fin 2) (s : Fin 4) : Prop := s.val/2=required.val
 instance (a : Fin 2) (s : Fin 4) : Decidable (plantSafe a s) := by unfold plantSafe; infer_instance

/-- In the actual registered plant, requesting its current bit keeps that bit
on EVERY ticket; the hidden mode still toggles. -/
 theorem C2_T3_each_plant_viable : ∀ (required:Fin 2) (s:Fin 4) (t:Fin 4),
    plantSafe required s →
      (nativePlant s required t).fault=none ∧ plantSafe required (nativeResult s required t) := by decide

 def pairSafe (s : Fin 4 × Fin 4) : Prop := plantSafe 0 s.1 ∧ plantSafe 1 s.2
 instance (s:Fin 4 × Fin 4) : Decidable (pairSafe s) := by unfold pairSafe; infer_instance
 def sharedResult (s : Fin 4 × Fin 4) (a : Fin 2) (t : Fin 4 × Fin 4) :=
    (nativeResult s.1 a t.1,nativeResult s.2 a t.2)

/-- The witness uses ticket zero in BOTH actual calls. It is an admitted
positive-weight branch of the declared fresh conditional four-ticket laws. -/
 theorem C2_T3_shared_command_unsafe : ∀ (s:Fin 4 × Fin 4) (a:Fin 2),
    pairSafe s → ¬pairSafe (sharedResult s a (0,0)) := by decide

 theorem C2_T3_separate_command_repair : ∀ (s:Fin 4 × Fin 4) (t:Fin 4 × Fin 4),
    pairSafe s → pairSafe (nativeResult s.1 0 t.1,nativeResult s.2 1 t.2) := by decide

/-- No safe postfixed set survives a shared-command predecessor, even one
with full state information. This is stronger than failure of a chosen table. -/
 theorem C2_T3_joint_postfixed_empty (X : (Fin 4 × Fin 4) → Prop)
    (post:∀ s,X s → pairSafe s ∧ ∃ a:Fin 2,∀ t:Fin 4 × Fin 4,X (sharedResult s a t)) :
    ∀ s,¬X s := by
   intro s hs
   obtain ⟨safe,a,all⟩:=post s hs
   have child:=(post (sharedResult s a (0,0)) (all (0,0))).1
   exact C2_T3_shared_command_unsafe s a safe child

 def leaky (eps:Rat) (lower:0≤eps) (upper:eps≤1) : Law Bool where
   atoms:=[(false,1-eps),(true,eps)]
   nonnegative:=by
     intro a w h; simp at h
     rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · linarith
     · exact lower
   normalized:=by simp [expectAtoms]

 theorem C2_T3_arbitrarily_small_leak (eps:Rat) (positive:0<eps) (upper:eps≤1) :
    ¬Every (leaky eps (le_of_lt positive) upper) (fun x=>x=false) := by
   intro h
   have bad:=h true eps (by simp [leaky]) positive
   cases bad

 theorem C2_T3_no_leak_safe : Every (leaky 0 (by norm_num) (by norm_num)) (fun x=>x=false) := by
   intro x w hm hw
   simp [leaky] at hm
   rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · rfl
   · norm_num at hw

end C2.Control.Controls
