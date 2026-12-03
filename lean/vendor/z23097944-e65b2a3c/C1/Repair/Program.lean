import C1.Phase4

/-! A small receiver-owned program. The source sends code, not receiver data.
The list stack is top-first; the executable Python stack is its reverse. No
provider or sender state is an argument of these instructions. -/
namespace C1.Repair

abbrev Private := Bool × Bool
inductive Op where
  | first | second | pair
  deriving DecidableEq, Repr
inductive Value where
  | bit (b : Bool)
  | pair (a b : Bool)
  deriving DecidableEq, Repr
abbrev Stack := List Value

def coarse : List Op := [.first]
def recipe : List Op := [.first,.second,.pair]

def step (x : Private) : Op → Stack → Option Stack
  | .first,s => some (.bit x.1::s)
  | .second,s => some (.bit x.2::s)
  | .pair,.bit b::.bit a::s => some (.pair a b::s)
  | .pair,_ => none

def stepWork (op : Op) (s : Stack) : Nat :=
  match op,s with
  | .first,_ | .second,_ => 2
  | .pair,.bit _::.bit _::_ => 3
  | .pair,_ => 1

/-- Actual structural recursion; failed instructions stop the word. -/
def execute (x : Private) : List Op → Stack → Option Value × Nat
  | [],[v] => (some v,1)
  | [],_ => (none,1)
  | op::ops,s =>
    match step x op s with
    | none => (none,stepWork op s)
    | some s' => let r:=execute x ops s'; (r.1,stepWork op s+r.2)

/-- Independent instruction judgments, before the successful-execution theorem. -/
inductive One (x : Private) : Op → Stack → Stack → Prop where
  | first (s) : One x .first s (.bit x.1::s)
  | second (s) : One x .second s (.bit x.2::s)
  | pair (a b : Bool) (s) : One x .pair (.bit b::.bit a::s) (.pair a b::s)

inductive Evaluates (x : Private) : List Op → Stack → Value → Nat → Prop where
  | done (v) : Evaluates x [] [v] v 1
  | cons (op ops s s' v n) : One x op s s' → Evaluates x ops s' v n →
      Evaluates x (op::ops) s v (stepWork op s+n)

theorem one_iff (x : Private) (op : Op) (s s' : Stack) :
    One x op s s' ↔ step x op s=some s' := by
  constructor
  · intro h; cases h <;> rfl
  · intro h
    cases op with
    | first => cases Option.some.inj h; exact .first s
    | second => cases Option.some.inj h; exact .second s
    | pair =>
      cases s with
      | nil => contradiction
      | cons v rest =>
        cases v with
        | pair a b => contradiction
        | bit b =>
          cases rest with
          | nil => contradiction
          | cons w tail =>
            cases w with
            | pair a c => contradiction
            | bit a => cases Option.some.inj h; exact .pair a b tail

theorem C1_T6_program_sound (x : Private) (p : List Op) (s : Stack) (v : Value) (n : Nat)
    (h : Evaluates x p s v n) : execute x p s=(some v,n) := by
  induction h with
  | done v => rfl
  | cons op ops s s' v n hs ht ih => simp [execute,(one_iff x op s s').mp hs,ih]

theorem C1_T6_program_complete (x : Private) (p : List Op) (s : Stack) (v : Value) (n : Nat)
    (h : execute x p s=(some v,n)) : Evaluates x p s v n := by
  induction p generalizing s n with
  | nil =>
    cases s with
    | nil => simp [execute] at h
    | cons w rest =>
      cases rest with
      | nil => cases h; exact .done _
      | cons z zs => simp [execute] at h
  | cons op ops ih =>
    cases hs : step x op s with
    | none => simp [execute,hs] at h
    | some s' =>
      rw [execute, hs] at h
      have he : (execute x ops s').1=some v := by
        exact congrArg Prod.fst h
      have hn : stepWork op s+(execute x ops s').2=n := by
        exact congrArg Prod.snd h
      have ht : execute x ops s'=(some v,(execute x ops s').2) := Prod.ext he rfl
      have hv:=ih s' (execute x ops s').2 ht
      rw [←hn]
      exact .cons op ops s s' v _ ((one_iff x op s s').mpr hs) hv

theorem C1_T6_program_iff (x : Private) (p : List Op) (s : Stack) (v : Value) (n : Nat) :
    execute x p s=(some v,n) ↔ Evaluates x p s v n :=
  ⟨C1_T6_program_complete x p s v n,C1_T6_program_sound x p s v n⟩

def codeBits : Op → List Bool
  | .first => [false,false]
  | .second => [false,true]
  | .pair => [true,false]

def encode : List Op → List Bool
  | [] => []
  | op::ops => codeBits op++encode ops

def decode : List Bool → Option (List Op)
  | [] => some []
  | false::false::bs => (decode bs).map (.first::·)
  | false::true::bs => (decode bs).map (.second::·)
  | true::false::bs => (decode bs).map (.pair::·)
  | _ => none

theorem C1_T6_decode_encode (p : List Op) : decode (encode p)=some p := by
  induction p with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [encode,codeBits,decode,ih]

theorem C1_T6_encode_length (p : List Op) : (encode p).length=2*p.length := by
  induction p with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [encode,codeBits,ih,Nat.mul_add,Nat.add_comm] <;> omega

theorem recipe_exec (x : Private) : execute x recipe []=(some (.pair x.1 x.2),8) := rfl
theorem coarse_exec (x : Private) : execute x coarse []=(some (.bit x.1),3) := rfl

/-- The receiver's declared challenge, distinct from the stochastic plant update. -/
def challenge (x : Private) : Private := (x.2,x.1)
def target (x : Private) : Bool := (challenge x).1
def view (p : List Op) (x : Private) := (execute x p []).1

def Delta (p : List Op) (x y : Private) : Prop := view p x=view p y ∧ target x≠target y
instance (p : List Op) (x y : Private) : Decidable (Delta p x y) := by unfold Delta; infer_instance

def defects (p : List Op) : Finset (Private × Private) := Finset.univ.filter (fun xy=>Delta p xy.1 xy.2)

theorem C1_T6_before_split (x y : Private) : Delta coarse x y ↔ x.1=y.1 ∧ x.2≠y.2 := by
  simp [Delta,view,coarse_exec,target,challenge]

theorem C1_T6_after_no_split (x y : Private) : ¬Delta recipe x y := by
  simp [Delta,view,recipe_exec,target,challenge]

theorem C1_T6_exact_defects : (defects coarse).card=4 ∧ defects recipe=∅ := by decide

theorem C1_T6_strict_reduction : defects recipe ⊂ defects coarse := by decide

theorem C1_T6_old_no_factor : ¬∃ f : Bool→Bool, ∀ x : Private,f x.1=target x := by
  rintro ⟨f,h⟩
  have a:=h (false,false); have b:=h (false,true)
  simp [target,challenge] at a b
  exact Bool.noConfusion (a.symm.trans b)

def readSecond : Option Value → Option Bool
  | some (.pair _ b) => some b
  | _ => none

theorem C1_T6_repaired_factor (x : Private) : readSecond (view recipe x)=some (target x) := rfl

/-- No external input appears in the actual VM. Changing an unused sender world
cannot affect this receiver-owned execution; this is not a confidentiality claim
about its deliberately exposed pair-valued port. -/
def withUnusedWorld (x : Private) (p : List Op) (_world : Bool) := execute x p []

theorem C1_T6_own_state_only (x : Private) (p : List Op) (a b : Bool) :
    withUnusedWorld x p a=withUnusedWorld x p b := rfl

end C1.Repair
