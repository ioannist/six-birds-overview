import ReceiptGeneration.Roles.Semantics
import ReceiptGeneration.Congruence

/-! A lossless typed source-role envelope, not six mutually exclusive classes.
Support tables stay support tables. P2 is activated by an actual realization
request, P3 by actual compared routes, and P6 by bound replay. -/
namespace ReceiptGeneration.Roles
open Semantic

inductive RequestNormal where
  | routes (n m : Nat) (f g : MapTable n m)
  | realizations (n m : Nat) (r : RelationTable n m)
  | exhaustive (n m : Nat) (r : RelationTable n m)
  | stationaryReadout (n : Nat) (f : MapTable n n) (E : Fin n → Int)
  | conjunction (p q : RequestNormal)

def RequestNormal.decode : RequestNormal → Request
  | .routes n m f g => .equal n m f g
  | .realizations n m r => .eachExists n m r
  | .exhaustive n m r => .eachForall n m r
  | .stationaryReadout n f E => .balance n f E
  | .conjunction p q => .conjunction p.decode q.decode

def normalizeRequest : Request → RequestNormal
  | .equal n m f g => .routes n m f g
  | .eachExists n m r => .realizations n m r
  | .eachForall n m r => .exhaustive n m r
  | .balance n f E => .stationaryReadout n f E
  | .conjunction p q => .conjunction (normalizeRequest p) (normalizeRequest q)

theorem decode_normalizeRequest (p : Request) : (normalizeRequest p).decode = p := by
  induction p with
  | equal => rfl
  | eachExists => rfl
  | eachForall => rfl
  | balance => rfl
  | conjunction p q ihp ihq => simp [normalizeRequest,RequestNormal.decode,ihp,ihq]

/-- Nontrivial semantics of the atomic adapters, including negative outcomes. -/
def RequestNormal.meaning : RequestNormal → Prop
  | .routes _ _ f g => (tableRoutes f g).Agrees
  | .realizations _ _ r => Nonempty (Specification.Realizer ⟨r⟩)
  | .exhaustive _ _ r => ∀ x y, r.«at» x y = true
  | .stationaryReadout _ f E => (balanceSquare f E).Commutes
  | .conjunction p q => p.meaning ∧ q.meaning

theorem normal_meaning (p : Request) : (normalizeRequest p).meaning ↔ p.truth := by
  induction p with
  | equal n m f g => exact tableRoutes_agrees f g
  | eachExists n m r => exact realization_iff_rows ⟨r⟩
  | eachForall => exact Iff.rfl
  | balance n f E => exact balance_is_identity_descent f E
  | conjunction p q hp hq => exact and_congr hp hq

/-- Complete, ordered positive and negative evidence for the original task. -/
def RequestNormal.check (p : RequestNormal) := p.decode.check

theorem normal_checked_correct (p : Request) :
    (normalizeRequest p).check.answer = true ↔ p.truth := by
  simp only [RequestNormal.check,Request.check,decode_normalizeRequest]
  exact p.eval_correct

/-- No catch-all residual constructor. The first four cases retain ordinary
object support and do not assert nontrivial role activation. -/
inductive NormalObject where
  | carrierSupport (n : Nat)
  | functionalGraph (n m : Nat) (f : MapTable n m)
  | relationFibers (n m : Nat) (r : RelationTable n m)
  | predicateFibers (n : Nat) (p : Fin n → Bool)
  | obligation (p : RequestNormal)
  | checkedObligation (p : RequestNormal) (result : Checked p.decode)

def NormalObject.decode : NormalObject → Object
  | .carrierSupport n => .carrier n
  | .functionalGraph n m f => .function n m f
  | .relationFibers n m r => .relation n m r
  | .predicateFibers n p => .predicate n p
  | .obligation p => .request p.decode
  | .checkedObligation p c => .checked p.decode c

def normalizeObject : Object → NormalObject
  | .carrier n => .carrierSupport n
  | .function n m f => .functionalGraph n m f
  | .relation n m r => .relationFibers n m r
  | .predicate n p => .predicateFibers n p
  | .request p => .obligation (normalizeRequest p)
  | .checked p c => .checkedObligation (normalizeRequest p)
      (by simpa only [decode_normalizeRequest] using c)

theorem decode_normalizeObject (o : Object) : (normalizeObject o).decode = o := by
  cases o with
  | carrier => rfl
  | function => rfl
  | relation => rfl
  | predicate => rfl
  | request p => simp [normalizeObject,NormalObject.decode,decode_normalizeRequest]
  | checked p c => simp [normalizeObject,NormalObject.decode,decode_normalizeRequest]

theorem normalization_injective (x y : Object) (h : normalizeObject x = normalizeObject y) : x = y := by
  have h' := congrArg NormalObject.decode h
  simpa only [decode_normalizeObject] using h'

/-- Arbitrary actual partial constructors are transported by the established
lossless maps; this preserves arity and undefinedness, not just success bits. -/
def transportConstructor (c : PartialConstructor Object) : PartialConstructor NormalObject where
  arity := c.arity
  run := fun args => (c.run (fun i => (args i).decode)).map normalizeObject

theorem constructor_commutes (c : PartialConstructor Object) (args : Fin c.arity → Object) :
    (transportConstructor c).run (fun i => normalizeObject (args i)) =
      (c.run args).map normalizeObject := by
  simp [transportConstructor,decode_normalizeObject]

theorem RG_T3_normal (o : Object) : (normalizeObject o).decode = o :=
  decode_normalizeObject o

/-- Coverage is over the declared Semantic.Object grammar, not all possible
SBT residuals. Every supplied generated record keeps its original tree. -/
def normalizeFormed {A : Type} {D : Doctrine Object A} {B : A → Prop}
    (o : Witnesses.FormedRecord D B) : NormalObject := normalizeObject o.record

theorem RG_T3_coverage {A : Type} {D : Doctrine Object A} {B : A → Prop}
    (o : Witnesses.FormedRecord D B) : (normalizeFormed o).decode = o.record :=
  decode_normalizeObject o.record

end ReceiptGeneration.Roles
