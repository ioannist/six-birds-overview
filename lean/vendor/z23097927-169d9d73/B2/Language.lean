import B2.System

namespace B2

/-- Finite-word tests and Boolean connectives. The language has no hidden-state
constants, raw-state equality, cardinality test, or proof-search constructor. -/
inductive Formula (σ : Signature) where
  | truth
  | defined (word : List σ.Command)
  | readEq (word : List σ.Command) (observation : σ.Observation)
      (value : σ.Value observation)
  | neg (formula : Formula σ)
  | conj (left right : Formula σ)

def Sat {σ : Signature} {X : Type} (S : System σ X) (x : X) : Formula σ → Prop
  | .truth => True
  | .defined w => ∃ y, run S w x = some y
  | .readEq w i v => ∃ y, run S w x = some y ∧ S.read i y = v
  | .neg p => ¬ Sat S x p
  | .conj p q => Sat S x p ∧ Sat S x q

/-- A failed run makes a positive read test false. It never produces a default
value; in particular `neg (readEq ...)` alone does not assert definedness. -/
def eval {σ : Signature} {X : Type} (S : System σ X) (x : X) : Formula σ → Bool
  | .truth => true
  | .defined w => match run S w x with | none => false | some _ => true
  | .readEq w i v => match run S w x with
    | none => false
    | some y => decide (S.read i y = v)
  | .neg p => !(eval S x p)
  | .conj p q => eval S x p && eval S x q

theorem eval_correct {σ : Signature} {X : Type} (S : System σ X)
    (x : X) (p : Formula σ) : eval S x p = true ↔ Sat S x p := by
  induction p with
  | truth => simp [eval, Sat]
  | defined w => cases h : run S w x <;> simp [eval, Sat, h]
  | readEq w i v => cases h : run S w x <;> simp [eval, Sat, h]
  | neg p ih =>
    have hb : (!(eval S x p)) = true ↔ ¬ eval S x p = true := by
      cases eval S x p <;> decide
    exact hb.trans (not_congr ih)
  | conj p q ihp ihq => simp only [eval, Sat, Bool.and_eq_true, ihp, ihq]

structure Pointed (σ : Signature) : Type 1 where
  Carrier : Type
  system : System σ Carrier
  initial : Carrier

def Pointed.satisfies {σ : Signature} (P : Pointed σ) (p : Formula σ) : Prop :=
  Sat P.system P.initial p

def AllStateLaw {σ : Signature} {X : Type} (S : System σ X) (p : Formula σ) : Prop :=
  ∀ x, Sat S x p

end B2
