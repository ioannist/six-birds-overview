import SixBirdsSAU.Framework.ProfileSyntax
import Mathlib.Logic.Equiv.Defs

/-!
A finite symbolic signature stores a sort count and a list of primitive types.
The grammar is independent of mechanism tags and mathematical implementations.
Actual carriers and operations occur only in interpretations. Bound variables,
application, products and functions retain checked types under substitution.
Dependent symbolic types and changes of the obligation grammar remain separate.
-/

namespace SixBirdsSAU.Framework.SignatureSyntax

inductive Ty (n : Nat) where
  | atom (s : Fin n)
  | arrow (domain range : Ty n)
  | product (left right : Ty n)

def Ty.denote (carriers : Fin n → Type u) : Ty n → Type u
  | .atom s => carriers s
  | .arrow a b => a.denote carriers → b.denote carriers
  | .product a b => a.denote carriers × b.denote carriers

structure Signature where
  sortCount : Nat
  primitiveTypes : List (Ty sortCount)

def Signature.primitiveCount (Sig : Signature) : Nat := Sig.primitiveTypes.length

def Signature.primitiveType (Sig : Signature) (s : Fin Sig.primitiveCount) : Ty Sig.sortCount :=
  Sig.primitiveTypes.get s

inductive Variable {n : Nat} : List (Ty n) → Ty n → Type where
  | here : Variable (t :: Γ) t
  | there : Variable Γ t → Variable (s :: Γ) t

inductive Term (Sig : Signature) : List (Ty Sig.sortCount) → Ty Sig.sortCount → Type where
  | variable : Variable Γ t → Term Sig Γ t
  | primitive (s : Fin Sig.primitiveCount) : Term Sig Γ (Sig.primitiveType s)
  | apply : Term Sig Γ (.arrow a b) → Term Sig Γ a → Term Sig Γ b
  | lambda : Term Sig (a :: Γ) b → Term Sig Γ (.arrow a b)
  | pair : Term Sig Γ a → Term Sig Γ b → Term Sig Γ (.product a b)
  | first : Term Sig Γ (.product a b) → Term Sig Γ a
  | second : Term Sig Γ (.product a b) → Term Sig Γ b

variable {Sig : Signature} {Γ Δ : List (Ty Sig.sortCount)} {t s a b : Ty Sig.sortCount}

structure Interpretation (Sig : Signature) where
  carriers : Fin Sig.sortCount → Type u
  primitives : (s : Fin Sig.primitiveCount) → (Sig.primitiveType s).denote carriers

def Environment (I : Interpretation Sig) (Γ : List (Ty Sig.sortCount)) :=
  (t : Ty Sig.sortCount) → Variable Γ t → t.denote I.carriers

def Environment.empty (I : Interpretation Sig) : Environment I [] := fun _ v => nomatch v

def Environment.extend {I : Interpretation Sig} (env : Environment I Γ)
    (value : t.denote I.carriers) : Environment I (t :: Γ)
  | _, .here => value
  | _, .there v => env _ v

def Term.eval (I : Interpretation Sig) : {Γ : List (Ty Sig.sortCount)} → {t : Ty Sig.sortCount} →
    Environment I Γ → Term Sig Γ t → t.denote I.carriers
  | _, _, env, .variable v => env _ v
  | _, _, _, .primitive s => I.primitives s
  | _, _, env, .apply f x => f.eval I env (x.eval I env)
  | _, _, env, .lambda body => fun x => body.eval I (env.extend x)
  | _, _, env, .pair x y => (x.eval I env, y.eval I env)
  | _, _, env, .first p => (p.eval I env).1
  | _, _, env, .second p => (p.eval I env).2

def Renaming (Γ Δ : List (Ty Sig.sortCount)) := (t : Ty Sig.sortCount) → Variable Γ t → Variable Δ t

def Renaming.lift (rename : Renaming Γ Δ) : Renaming (s :: Γ) (s :: Δ)
  | _, .here => .here
  | _, .there v => .there (rename _ v)

def Term.rename : {Γ Δ : List (Ty Sig.sortCount)} → {t : Ty Sig.sortCount} →
    Renaming Γ Δ → Term Sig Γ t → Term Sig Δ t
  | _, _, _, rename, .variable v => .variable (rename _ v)
  | _, _, _, _, .primitive s => .primitive s
  | _, _, _, rename, .apply f x => .apply (f.rename rename) (x.rename rename)
  | _, _, _, rename, .lambda body => .lambda (body.rename rename.lift)
  | _, _, _, rename, .pair x y => .pair (x.rename rename) (y.rename rename)
  | _, _, _, rename, .first p => .first (p.rename rename)
  | _, _, _, rename, .second p => .second (p.rename rename)

def Environment.pullback {I : Interpretation Sig} (env : Environment I Δ)
    (rename : Renaming Γ Δ) : Environment I Γ := fun t v => env t (rename t v)

theorem Environment.pullback_extend {I : Interpretation Sig} (env : Environment I Δ)
    (rename : Renaming Γ Δ) {s : Ty Sig.sortCount} (x : s.denote I.carriers) :
    (env.extend x).pullback rename.lift = (env.pullback rename).extend x := by
  funext t v
  cases v <;> rfl

theorem Term.rename_eval (I : Interpretation Sig) (env : Environment I Δ)
    (rename : Renaming Γ Δ) (term : Term Sig Γ t) :
    (term.rename rename).eval I env = term.eval I (env.pullback rename) := by
  induction term generalizing Δ with
  | «variable» => rfl
  | primitive => rfl
  | apply f x hf hx => simp only [Term.rename, Term.eval, hf, hx]
  | lambda body ih =>
    funext x
    simpa only [Term.rename, Term.eval, Environment.pullback_extend] using
      ih (env.extend x) rename.lift
  | pair x y hx hy => simp only [Term.rename, Term.eval, hx, hy]
  | first p hp => simp only [Term.rename, Term.eval, hp]
  | second p hp => simp only [Term.rename, Term.eval, hp]

def Substitution (Γ Δ : List (Ty Sig.sortCount)) := (t : Ty Sig.sortCount) → Variable Γ t → Term Sig Δ t

def Substitution.lift (substitute : Substitution Γ Δ) : Substitution (s :: Γ) (s :: Δ)
  | _, .here => .variable .here
  | _, .there v => (substitute _ v).rename (fun _ => Variable.there)

def Term.substitute : {Γ Δ : List (Ty Sig.sortCount)} → {t : Ty Sig.sortCount} →
    Substitution Γ Δ → Term Sig Γ t → Term Sig Δ t
  | _, _, _, substitute, .variable v => substitute _ v
  | _, _, _, _, .primitive s => .primitive s
  | _, _, _, substitute, .apply f x => .apply (f.substitute substitute) (x.substitute substitute)
  | _, _, _, substitute, .lambda body => .lambda (body.substitute substitute.lift)
  | _, _, _, substitute, .pair x y => .pair (x.substitute substitute) (y.substitute substitute)
  | _, _, _, substitute, .first p => .first (p.substitute substitute)
  | _, _, _, substitute, .second p => .second (p.substitute substitute)

def Environment.substituted {I : Interpretation Sig} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) : Environment I Γ :=
  fun t v => (substitute t v).eval I env

theorem Environment.substituted_extend {I : Interpretation Sig} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) {s : Ty Sig.sortCount} (x : s.denote I.carriers) :
    (env.extend x).substituted substitute.lift = (env.substituted substitute).extend x := by
  funext t v
  cases v with
  | here => rfl
  | there v =>
    change ((substitute _ v).rename (fun _ => Variable.there)).eval I (env.extend x) = _
    rw [Term.rename_eval]
    rfl

theorem Term.substitute_eval (I : Interpretation Sig) (env : Environment I Δ)
    (substitute : Substitution Γ Δ) (term : Term Sig Γ t) :
    (term.substitute substitute).eval I env = term.eval I (env.substituted substitute) := by
  induction term generalizing Δ with
  | «variable» => rfl
  | primitive => rfl
  | apply f x hf hx => simp only [Term.substitute, Term.eval, hf, hx]
  | lambda body ih =>
    funext x
    simpa only [Term.substitute, Term.eval, Environment.substituted_extend] using
      ih (env.extend x) substitute.lift
  | pair x y hx hy => simp only [Term.substitute, Term.eval, hx, hy]
  | first p hp => simp only [Term.substitute, Term.eval, hp]
  | second p hp => simp only [Term.substitute, Term.eval, hp]

def Substitution.head (value : Term Sig Γ a) : Substitution (a :: Γ) Γ
  | _, .here => value
  | _, .there v => .variable v

theorem Term.beta_eval (I : Interpretation Sig) (env : Environment I Γ)
    (body : Term Sig (a :: Γ) b) (value : Term Sig Γ a) :
    (body.substitute (Substitution.head value)).eval I env =
      (.apply (.lambda body) value : Term Sig Γ b).eval I env := by
  rw [Term.substitute_eval]
  change body.eval I (env.substituted (Substitution.head value)) =
    body.eval I (env.extend (value.eval I env))
  congr 1
  funext t v
  cases v <;> rfl

/-- A syntax record, with no interpretation or material witness fields. -/
structure Skeleton (Sig : Signature) where
  structureType : Ty Sig.sortCount
  expressionType : Ty Sig.sortCount
  program : Term Sig [] (.arrow structureType expressionType)

/-- The common obligation grammar and an actual selected-expression body. -/
structure Profile (Sig : Signature) where
  obligations : ProfileSyntax.Skeleton
  expression : Skeleton Sig

structure Instance (S : Profile Sig) where
  interpretation : Interpretation Sig
  promoted : S.expression.structureType.denote interpretation.carriers

def erase : (S : Profile Sig) × Instance S → Profile Sig := fun I => I.1

/-- A typed presentation of the actual selected constructor, for every promoted
input. Domain factories prove this equation from their operations. A certificate
or source inference rule cannot be inferred from this equation alone. -/
structure Realization {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (S : Profile Sig) where
  interpretation : Interpretation.{u} Sig
  structureEquiv : B.Structure ≃ S.expression.structureType.denote interpretation.carriers
  expressionEquiv : B.Expression ≃ S.expression.expressionType.denote interpretation.carriers
  evaluates : ∀ U, S.expression.program.eval interpretation (Environment.empty interpretation)
    (structureEquiv U) = expressionEquiv (B.expression U)

def Realization.instance {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} (R : Realization B S) (U : B.Structure) :
    Instance S := ⟨R.interpretation, R.structureEquiv U⟩

def Realization.decodedExpression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} (R : Realization B S) (U : B.Structure) :
    B.Expression :=
  R.expressionEquiv.symm
    (S.expression.program.eval R.interpretation (Environment.empty R.interpretation)
      (R.structureEquiv U))

theorem Realization.decoded_expression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} (R : Realization B S) (U : B.Structure) :
    R.decodedExpression U = B.expression U := by
  unfold decodedExpression
  rw [R.evaluates]
  exact R.expressionEquiv.symm_apply_apply _

theorem Realization.returns_iff {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} (R : Realization B S)
    (U : B.Structure) (answer : Ans0 P p) :
    B.returns (R.decodedExpression U) answer ↔ B.returns (B.expression U) answer := by
  rw [R.decoded_expression]

theorem Realization.erasure {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} (R : Realization B S) (U : B.Structure) :
    erase ⟨S, R.instance U⟩ = S := rfl

/-- Both the typed expression body and the original six conditions are checked.
The theorem input is an actual certificate, not opaque field propositions. -/
structure CertifiedRealization {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (S : Profile Sig) (U : B.Structure) (answer : Ans0 P p) where
  realization : Realization.{u} B S
  obligationSyntax : S.obligations = ProfileSyntax.representationSkeleton
  certificate : RepresentationProofPackage B U answer

theorem CertifiedRealization.validated {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile Sig} {U : B.Structure} {answer : Ans0 P p}
    (C : CertifiedRealization B S U answer) :
    (⟨ProfileSyntax.contextInterpretation B U answer⟩ :
      ProfileSyntax.Instance S.obligations).Validated := by
  rw [C.obligationSyntax]
  exact (ProfileSyntax.context_instance_validated_iff B U answer).mpr ⟨C.certificate⟩

/-- A declared algebraic law is finite typed syntax. Its truth in a material
interpretation is a separate mathematical obligation. -/
structure Equation (Sig : Signature) where
  context : List (Ty Sig.sortCount)
  type : Ty Sig.sortCount
  left : Term Sig context type
  right : Term Sig context type

def Equation.Holds {Sig : Signature} (law : Equation Sig) (I : Interpretation Sig) : Prop :=
  ∀ env : Environment I law.context, law.left.eval I env = law.right.eval I env

structure Theory where
  signature : Signature
  laws : List (Equation signature)

def Theory.Models (T : Theory) (I : Interpretation T.signature) : Prop :=
  ∀ law, law ∈ T.laws → law.Holds I

def zero_sort_elim : Ty 0 → False
  | .atom s => Fin.elim0 s
  | .arrow a _ => zero_sort_elim a
  | .product a _ => zero_sort_elim a

theorem zero_sorts_no_profile (Sig : Signature) (zero : Sig.sortCount = 0) :
    ¬ Nonempty (Profile Sig) := by
  rintro ⟨S⟩
  exact zero_sort_elim (cast (congrArg Ty zero) S.expression.structureType)

/-- The erased descriptor includes the whole finite signature, never its
material interpretation or a family witness. -/
structure ErasedProfile where
  signature : Signature
  profile : Profile signature

end SixBirdsSAU.Framework.SignatureSyntax
