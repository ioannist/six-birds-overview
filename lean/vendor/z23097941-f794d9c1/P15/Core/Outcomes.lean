import P15.Core.FiniteLaw

namespace P15.Effects
inductive Status (A : Type) where
 | ok (a : A)
 | refused (reason : String)
 | fault (reason : String)
 deriving DecidableEq, Repr

structure Result (S A : Type) where
  status : Status A
  state : S
  work : Nat
  history : List String
  deriving DecidableEq, Repr

def pure (a : A) (s : S) : Result S A := ⟨.ok a,s,0,[]⟩

def bind (r : Result S A) (k : A → S → Result S B) : Result S B :=
  match r.status with
  | .refused e => ⟨.refused e,r.state,r.work,r.history⟩
  | .fault e => ⟨.fault e,r.state,r.work,r.history⟩
  | .ok a => let t:=k a r.state
             ⟨t.status,t.state,r.work+t.work,r.history++t.history⟩

@[simp] theorem P15_T1_left_unit (a : A) (s : S) (k : A → S → Result S B) :
    bind (pure a s) k=k a s := by
  simp [bind,pure]

@[simp] theorem P15_T1_right_unit (r : Result S A) : bind r pure=r := by
  cases r with
  | mk status state work history => cases status <;> simp [bind,pure]

theorem P15_T1_bind_assoc (r : Result S A) (f : A → S → Result S B)
    (g : B → S → Result S C) :
    bind (bind r f) g=bind r (fun a s => bind (f a s) g) := by
  cases r with
  | mk status state work history =>
      cases status with
      | refused e => rfl
      | fault e => rfl
      | ok a =>
          cases h:f a state with
          | mk outcome state' work' history' =>
              cases outcome <;> simp [bind,h,Nat.add_assoc,List.append_assoc]

theorem P15_T1_fault_keeps_effects (s : S) (w : Nat) (h : List String)
    (e : String) (k : A → S → Result S B) :
    bind (⟨.fault e,s,w,h⟩ : Result S A) k=⟨.fault e,s,w,h⟩ := rfl

theorem P15_T1_late_refusal_keeps_prefix (a : A) (s t : S) (w v : Nat)
    (h j : List String) (e : String) :
    bind (⟨.ok a,s,w,h⟩ : Result S A)
      (fun _ _ => (⟨.refused e,t,v,j⟩ : Result S B))=
      ⟨.refused e,t,w+v,h++j⟩ := rfl

/-- Typed computations form a separate category, not the kernel equality quotient. -/
abbrev Computation (S A B : Type) := A → S → Result S B

def compose (f : Computation S A B) (g : Computation S B C) : Computation S A C :=
  fun a s => bind (f a s) g

theorem P15_T1_execution_assoc (f : Computation S A B) (g : Computation S B C)
    (h : Computation S C D) : compose (compose f g) h=compose f (compose g h) := by
  funext a s; exact P15_T1_bind_assoc _ _ _

end P15.Effects
