import ReceiptGeneration.Semantics
import ReceiptGeneration.Witnesses
import ReceiptGeneration.Recognition

/-! Source-aligned interpretations, constructed AFTER the role-free carrier.
No role tag occurs in the definition of provider rank. Nontrivial activity is
an additional witness, not a consequence of possessing one of these types. -/
namespace ReceiptGeneration.Roles
open Semantic
universe u v w

structure DescentSquare (X : Type u) (Q : Type v) (Y : Type w) where
  quotient : X → Q
  observation : X → Y
  candidate : Q → Y

def DescentSquare.Commutes {X : Type u} {Q : Type v} {Y : Type w}
    (s : DescentSquare X Q Y) : Prop :=
  ∀ x, s.candidate (s.quotient x) = s.observation x

structure SplitPair {X : Type u} {Q : Type v} {Y : Type w}
    (q : X → Q) (h : X → Y) where
  left : X
  right : X
  same : q left = q right
  different : h left ≠ h right

theorem split_excludes_every_factor {X : Type u} {Q : Type v} {Y : Type w}
    {q : X → Q} {h : X → Y} (p : SplitPair q h) :
    ¬ ∃ f : Q → Y, ∀ x, f (q x) = h x := by
  rintro ⟨f,hf⟩
  apply p.different
  calc
    h p.left = f (q p.left) := (hf _).symm
    _ = f (q p.right) := congrArg f p.same
    _ = h p.right := hf _

/-- Actual reached quotient, including an empty domain. -/
def Reached {X : Type u} {Y : Type v} (q : X → Y) :=
  { y : Y // ∃ x, q x = y }
def reachedMap {X : Type u} {Y : Type v} (q : X → Y) (x : X) : Reached q :=
  ⟨q x,⟨x,rfl⟩⟩

theorem reachedMap_surjective {X : Type u} {Y : Type v} (q : X → Y)
    (y : Reached q) : ∃ x, reachedMap q x = y := by
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

theorem reachedMap_kernel {X : Type u} {Y : Type v} (q : X → Y) (x y : X) :
    reachedMap q x = reachedMap q y ↔ q x = q y :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

noncomputable def reachedFactor {X : Type u} {Y : Type v} {Z : Type w}
    (q : X → Y) (h : X → Z) : Reached q → Z :=
  fun y => h (Classical.choose y.property)

theorem reachedFactor_correct {X : Type u} {Y : Type v} {Z : Type w}
    (q : X → Y) (h : X → Z)
    (constant : ∀ x y, q x = q y → h x = h y) (x : X) :
    reachedFactor q h (reachedMap q x) = h x := by
  apply constant
  exact Classical.choose_spec (reachedMap q x).property

theorem reachedFactor_unique {X : Type u} {Y : Type v} {Z : Type w}
    (q : X → Y) (f g : Reached q → Z)
    (same : ∀ x, f (reachedMap q x) = g (reachedMap q x)) : f = g := by
  funext y
  obtain ⟨x,rfl⟩ := reachedMap_surjective q y
  exact same x

/-- P2 has a request and realization relation, not an arbitrary predicate tag. -/
structure Specification (n m : Nat) where
  admits : RelationTable n m

def Specification.Realizer {n m : Nat} (s : Specification n m) :=
  { f : MapTable n m // ∀ x, s.admits.«at» x (f.«at» x) = true }

theorem realization_iff_rows {n m : Nat} (s : Specification n m) :
    Nonempty s.Realizer ↔ ∀ x, ∃ y, s.admits.«at» x y = true := by
  classical
  constructor
  · rintro ⟨f⟩ x
    exact ⟨f.val.«at» x,f.property x⟩
  · intro h
    exact ⟨⟨⟨fun x => Classical.choose (h x)⟩,fun x => Classical.choose_spec (h x)⟩⟩

/-- P3 compares actual admissible function-table routes through matching types. -/
abbrev MapPath := @Semantic.Path Nat (fun n m => MapTable n m)
def mapPathDenote {n m : Nat} : MapPath n m → MapTable n m
  | .nil _ => identity _
  | .cons e p => compose e (mapPathDenote p)

theorem mapPathDenote_append {n m k : Nat} (p : MapPath n m) (q : MapPath m k) :
    (mapPathDenote (p.append q)).«at» = (compose (mapPathDenote p) (mapPathDenote q)).«at» := by
  induction p with
  | nil _ => rfl
  | cons e p ih =>
      funext x
      exact congrFun (ih q) (e.«at» x)

structure RouteComparison (n m : Nat) where
  left : MapPath n m
  right : MapPath n m

def RouteComparison.Agrees {n m : Nat} (r : RouteComparison n m) : Prop :=
  ∀ x, (mapPathDenote r.left).«at» x = (mapPathDenote r.right).«at» x

def tableRoutes {n m : Nat} (f g : MapTable n m) : RouteComparison n m :=
  ⟨.cons f (.nil m),.cons g (.nil m)⟩

theorem tableRoutes_agrees {n m : Nat} (f g : MapTable n m) :
    (tableRoutes f g).Agrees ↔ ∀ x, f.«at» x = g.«at» x := Iff.rfl

/-- Balance is a real descent square, not a generic audit label. -/
def balanceSquare {n : Nat} (f : MapTable n n) (E : Fin n → Int) :
    DescentSquare (Fin n) Int Int :=
  ⟨E,fun x => E (f.«at» x),id⟩

theorem balance_is_identity_descent {n : Nat} (f : MapTable n n) (E : Fin n → Int) :
    (balanceSquare f E).Commutes ↔ (Request.balance n f E).truth := by
  constructor <;> intro h x <;> exact (h x).symm

/-- P4 is an actual monotone stage family; activity requires a strict link. -/
def StrictStage {U : Type u} (G : RuleGrammar U) (B : U → Prop) (n : Nat) : Prop :=
  ∃ x, Stage G B (n+1) x ∧ ¬ Stage G B n x

theorem stage_architecture {U : Type u} (G : RuleGrammar U) (B : U → Prop)
    {i j : Nat} (h : i ≤ j) : ∀ x, Stage G B i x → Stage G B j x :=
  stage_mono G B h

/-- P6 uses the existing source-bound constructor. Checked truth alone is only
one component of its audit and does not prove physical occurrence. -/
def auditFormation {U : Type u} {A : Type v} {D : Doctrine U A} {B : A → Prop}
    (P : Receipts.Policy D.grammar) (H : List (Receipts.Event D.grammar))
    {x : U} (d : Witnesses.Tree D B x) : Witnesses.Lifted D B P H x :=
  Witnesses.lift P H d

theorem auditFormation_history {U : Type u} {A : Type v} {D : Doctrine U A} {B : A → Prop}
    (P : Receipts.Policy D.grammar) (H : List (Receipts.Event D.grammar))
    {x : U} (d : Witnesses.Tree D B x) :
    (auditFormation P H d).history = H ++ d.events P [] := rfl

/-- Nondegenerate examples are values with actual semantic proofs. -/
def boolSplit : SplitPair (fun _ : Bool => ()) (fun x : Bool => x) :=
  ⟨false,true,rfl,by decide⟩

theorem boolSplit_obstructs : ¬ ∃ f : Unit → Bool, ∀ x : Bool, f () = x :=
  split_excludes_every_factor boolSplit

theorem singleton_no_split : ¬ Nonempty (SplitPair (fun _ : Unit => ()) (fun _ : Unit => ())) := by
  rintro ⟨p⟩
  exact p.different rfl

end ReceiptGeneration.Roles
