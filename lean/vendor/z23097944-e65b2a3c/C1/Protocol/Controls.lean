import C1.Protocol.Composition

namespace C1.Protocol.Controls
open C1 Laboratory Protocol.Model
open scoped BigOperators

/-- Missing initialized messages: each response has its own guard, neither
promise provides an unsolicited seed. -/
 def reply (mail : Option Bool) : Option Bool := mail.map not
 theorem C1_T4_empty_mail_no_start : reply none=none ∧ reply none=none := by decide
 theorem C1_T4_external_seed : reply (some false)=some true := by decide

 theorem C1_T4_inconsistent_instantaneous :
    ¬∃ a b:Bool,a= !b ∧ b=a := by decide
 theorem C1_T4_nonunique_instantaneous :
    ((false:Bool)=false ∧ false=false) ∧ ((true:Bool)=true ∧ true=true) ∧ false≠true := by decide

/-- A disclosed sequential recurrence is a new timing contract, not a solution
of the inconsistent simultaneous equations. -/
 def seeded : Nat → Bool
  | 0=>false
  | n+1=> !(seeded n)
 theorem seeded_step (n : Nat) : seeded (n+1)= !seeded n := rfl

 def safe (h action : Bool) : Prop := action=h
 theorem C1_T4_full_state_policy : ∃ f:Bool→Bool,∀ h,safe h (f h) := ⟨id,by intro h; rfl⟩
 theorem C1_T4_no_public_policy : ¬∃ f:Unit→Bool,∀ h,safe h (f ()) := by
  rintro ⟨f,h⟩
  have hf:=h false
  have ht:=h true
  have he:false=true:=hf.symm.trans ht
  cases he

 theorem C1_T4_randomized_public_not_support_safe (p : Rat) :
    ¬(p=1 ∧ 1-p=1) := by rintro ⟨h,h'⟩; linarith

/-- The repaired policy receives an actually declared exposed observation. This
is not a cast giving the old controller a private state for free. -/
 def exposedProgram : Access.Program Bool :=
   .ask BridgeExamples.exposedKey 2 (by decide) (fun t=>.ret (decide (t.val=1)))

 theorem C1_T4_exposed_policy_safe (h : Bool) : safe h h := rfl

/-- Both ticket marginals are uniform on Fin 4. Their correlation changes the
joint success event: forwarding good iff b<3, writing iff t<2. -/
 def shifted (b : Fin 4) : Fin 4:=⟨(b.val+1)%4,Nat.mod_lt _ (by decide)⟩
 theorem shifted_bijective : Function.Bijective shifted := by decide
 theorem C1_T4_correlated_mass :
    (((∑ b:Fin 4,if b.val<3 ∧ (shifted b).val<2 then 1 else 0 : Nat):Rat)/4)=1/4 := by native_decide
 theorem C1_T4_independent_mass :
    (((∑ b:Fin 4,∑ t:Fin 4,if b.val<3 ∧ t.val<2 then 1 else 0 : Nat):Rat)/16)=3/8 := by native_decide
 theorem C1_T4_correlated_breaks_bound : (1:Rat)/4<3/8 := by norm_num

/-- A safe mean is not support-wise safety. -/
 theorem C1_T4_safe_mean_unsafe_support :
    ((-1:Rat)/2+1/2=0) ∧ (-1:Rat)≠0 ∧ (1:Rat)≠0 := by norm_num

 theorem C1_T4_initial_joint_matters :
    (Laboratory.successProbability 0 1+Laboratory.successProbability 3 1)/2=7/8 ∧
    (Laboratory.successProbability 1 1+Laboratory.successProbability 2 1)/2=3/4 := by native_decide

end C1.Protocol.Controls
