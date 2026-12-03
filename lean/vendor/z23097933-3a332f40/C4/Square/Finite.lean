import C4.Square.Exact
namespace C4.Square.Finite
variable {A B : Type} [DecidableEq B]

def findDefect (left right : A → B) : List A → Option A
 | [] => none
 | x::xs => if left x=right x then findDefect left right xs else some x

theorem findDefect_none (f g : A → B) (xs : List A) :
    findDefect f g xs=none ↔ ∀ x∈xs,f x=g x := by
  induction xs with
  | nil => simp [findDefect]
  | cons x xs ih =>
    by_cases h:f x=g x
    · simp [findDefect,h,ih]
    · simp [findDefect,h]

theorem findDefect_sound (f g : A → B) (xs : List A) (x : A)
    (h : findDefect f g xs=some x) : x∈xs ∧ f x≠g x := by
  induction xs with
  | nil => simp [findDefect] at h
  | cons a xs ih =>
    by_cases he:f a=g a
    · have ht : findDefect f g xs=some x := by simpa [findDefect,he] using h
      obtain ⟨hm,hn⟩:=ih ht
      exact ⟨by simp [hm],hn⟩
    · have hx : a=x := by simpa [findDefect,he] using h
      subst x
      exact ⟨by simp,he⟩

inductive Evidence (A : Type) where
 | exact
 | defect (input : A)

def decideSquare (f g : A → B) (xs : List A) : Evidence A :=
  match findDefect f g xs with
  | none => .exact
  | some x => .defect x

def Meaning (f g : A → B) (xs : List A) : Evidence A → Prop
 | .exact => ∀ x∈xs,f x=g x
 | .defect x => x∈xs ∧ f x≠g x

instance [DecidableEq A] (f g : A → B) (xs : List A) (e : Evidence A) : Decidable (Meaning f g xs e) := by
  cases e <;> unfold Meaning <;> infer_instance

def check [DecidableEq A] (f g : A → B) (xs : List A) (e : Evidence A) : Bool :=
  decide (Meaning f g xs e)

theorem C4_T1_finite_constructor (f g : A → B) (xs : List A) :
    Meaning f g xs (decideSquare f g xs) := by
  unfold decideSquare
  cases h:findDefect f g xs with
  | none => exact (findDefect_none f g xs).mp h
  | some x => exact findDefect_sound f g xs x h

theorem C4_T1_finite_checker [DecidableEq A] (f g : A → B) (xs : List A) (e) :
    check f g xs e=true ↔ Meaning f g xs e := by simp [check]

theorem C4_T1_complete_scope (f g : A → B) (xs : List A) (S : A → Prop)
    (coverage : ∀ x,S x ↔ x∈xs) :
    (∀ x∈xs,f x=g x) ↔ (∀ x,S x → f x=g x) := by
  constructor
  · intro h x hx; exact h x ((coverage x).mp hx)
  · intro h x hx; exact h x ((coverage x).mpr hx)

/-- Literal finite map data and its explicitly checked type shape. -/
structure MapData where
 «target» : Nat
 rows : List (Option Nat)
 deriving DecidableEq,Repr

def MapData.valid (m : MapData) : Bool :=
  m.rows.all (fun v => match v with | none=>true | some j=>decide (j<MapData.target m))

def MapData.eval (m : MapData) (x : Option Nat) : Option Nat :=
  x.bind (fun i => (m.rows[i]?).join)

structure SquareData where
 h0 : MapData
 h1 : MapData
 uA : MapData
 uB : MapData
 observation : List Nat
 scope : List Nat
 deriving DecidableEq,Repr

def SquareData.valid (d : SquareData) : Bool :=
 d.h0.valid && d.h1.valid && d.uA.valid && d.uB.valid &&
 decide (d.h0.rows.length=d.uA.rows.length ∧ MapData.target d.h0=d.uB.rows.length ∧
    MapData.target d.uA=d.h1.rows.length ∧ MapData.target d.h1=MapData.target d.uB ∧
    d.observation.length=MapData.target d.h1) &&
 d.scope.all (fun i => decide (i<d.h0.rows.length)) && decide d.scope.Nodup

def SquareData.left (d : SquareData) (x : Nat) : Option Nat :=
  (d.h1.eval (d.uA.eval (some x))).bind (fun j => d.observation[j]?)
def SquareData.right (d : SquareData) (x : Nat) : Option Nat :=
  (d.uB.eval (d.h0.eval (some x))).bind (fun j => d.observation[j]?)

structure DataCertificate where
 square : SquareData
 defect : Option Nat
 deriving DecidableEq,Repr

def evidence (o : Option Nat) : Evidence Nat := o.elim .exact .defect

def dataCheck (c : DataCertificate) : Bool :=
  c.square.valid && check c.square.left c.square.right c.square.scope (evidence c.defect)

theorem C4_T1_literal_certificate (c : DataCertificate) (h : dataCheck c=true) :
    c.square.valid=true ∧ Meaning c.square.left c.square.right c.square.scope (evidence c.defect) := by
  simpa [dataCheck,check] using h

end C4.Square.Finite
