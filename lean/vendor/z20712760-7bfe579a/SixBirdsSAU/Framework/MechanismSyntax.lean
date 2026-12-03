import SixBirdsSAU.Framework.ProfileSyntax
import Mathlib.Logic.Equiv.Defs

/-!
Typed expression bodies for four concrete mechanism signatures. The syntax has
finite formal sorts and primitive names, with application, binding and products.
Interpretations supply the material carriers and operations separately. The
signatures constrain types; their names alone imply no algebraic law, descent,
certificate, completeness or classification up to presentation isomorphism.
-/

namespace SixBirdsSAU.Framework.MechanismSyntax

inductive Mechanism where
  | root | coefficient | invariant | obstruction
  deriving DecidableEq, Repr

inductive RootSort where
  | state
  deriving DecidableEq, Repr

inductive CoefficientSort where
  | base | promoted | polynomial
  deriving DecidableEq, Repr

inductive InvariantSort where
  | promoted | automorphism
  deriving DecidableEq, Repr

inductive ObstructionSort where
  | cochain | obstruction | cycle | base
  deriving DecidableEq, Repr

def Carrier : Mechanism → Type
  | .root => RootSort
  | .coefficient => CoefficientSort
  | .invariant => InvariantSort
  | .obstruction => ObstructionSort

inductive Ty (m : Mechanism) where
  | atom (s : Carrier m)
  | arrow (domain range : Ty m)
  | product (left right : Ty m)

def Ty.denote (carriers : Carrier m → Type u) : Ty m → Type u
  | .atom s => carriers s
  | .arrow a b => a.denote carriers → b.denote carriers
  | .product a b => a.denote carriers × b.denote carriers

inductive Symbol : (m : Mechanism) → Ty m → Type where
  | point : Symbol .coefficient (.atom .base)
  | embed : Symbol .coefficient (.arrow (.atom .base) (.atom .promoted))
  | add : Symbol .coefficient
      (.arrow (.atom .promoted) (.arrow (.atom .promoted) (.atom .promoted)))
  | polynomialEval : Symbol .coefficient
      (.arrow (.atom .promoted) (.arrow (.atom .polynomial) (.atom .promoted)))
  | coefficient : Symbol .coefficient (.arrow (.atom .promoted) (.atom .base))
  | action : Symbol .invariant
      (.arrow (.atom .automorphism) (.arrow (.atom .promoted) (.atom .promoted)))
  | orbitSum : Symbol .invariant
      (.arrow (.arrow (.atom .automorphism) (.atom .promoted)) (.atom .promoted))
  | orbitProduct : Symbol .invariant
      (.arrow (.arrow (.atom .automorphism) (.atom .promoted)) (.atom .promoted))
  | quotient : Symbol .obstruction (.arrow (.atom .cochain) (.atom .obstruction))
  | period : Symbol .obstruction
      (.arrow (.atom .cycle) (.arrow (.atom .cochain) (.atom .base)))

inductive Variable : List (Ty m) → Ty m → Type where
  | here : Variable (t :: Γ) t
  | there : Variable Γ t → Variable (s :: Γ) t

inductive Term (m : Mechanism) : List (Ty m) → Ty m → Type where
  | variable : Variable Γ t → Term m Γ t
  | symbol : Symbol m t → Term m Γ t
  | apply : Term m Γ (.arrow a b) → Term m Γ a → Term m Γ b
  | lambda : Term m (a :: Γ) b → Term m Γ (.arrow a b)
  | pair : Term m Γ a → Term m Γ b → Term m Γ (.product a b)
  | first : Term m Γ (.product a b) → Term m Γ a
  | second : Term m Γ (.product a b) → Term m Γ b

variable {m : Mechanism} {Γ Δ : List (Ty m)} {t s a b : Ty m}

structure Interpretation (m : Mechanism) where
  carriers : Carrier m → Type u
  symbols : {t : Ty m} → Symbol m t → t.denote carriers

def Environment (I : Interpretation m) (Γ : List (Ty m)) :=
  (t : Ty m) → Variable Γ t → t.denote I.carriers

def Environment.empty (I : Interpretation m) : Environment I [] := fun _ v => nomatch v

def Environment.extend {I : Interpretation m} (env : Environment I Γ)
    (value : t.denote I.carriers) : Environment I (t :: Γ)
  | _, .here => value
  | _, .there v => env _ v

def Term.eval (I : Interpretation m) : {Γ : List (Ty m)} → {t : Ty m} →
    Environment I Γ → Term m Γ t → t.denote I.carriers
  | _, _, env, .variable v => env _ v
  | _, _, _, .symbol s => I.symbols s
  | _, _, env, .apply f x => f.eval I env (x.eval I env)
  | _, _, env, .lambda body => fun x => body.eval I (env.extend x)
  | _, _, env, .pair x y => (x.eval I env, y.eval I env)
  | _, _, env, .first p => (p.eval I env).1
  | _, _, env, .second p => (p.eval I env).2

def Renaming (Γ Δ : List (Ty m)) := (t : Ty m) → Variable Γ t → Variable Δ t

def Renaming.lift (rename : Renaming Γ Δ) : Renaming (s :: Γ) (s :: Δ)
  | _, .here => .here
  | _, .there v => .there (rename _ v)

def Term.rename : {Γ Δ : List (Ty m)} → {t : Ty m} →
    Renaming Γ Δ → Term m Γ t → Term m Δ t
  | _, _, _, rename, .variable v => .variable (rename _ v)
  | _, _, _, _, .symbol s => .symbol s
  | _, _, _, rename, .apply f x => .apply (f.rename rename) (x.rename rename)
  | _, _, _, rename, .lambda body => .lambda (body.rename rename.lift)
  | _, _, _, rename, .pair x y => .pair (x.rename rename) (y.rename rename)
  | _, _, _, rename, .first p => .first (p.rename rename)
  | _, _, _, rename, .second p => .second (p.rename rename)

def Environment.pullback {I : Interpretation m} (env : Environment I Δ)
    (rename : Renaming Γ Δ) : Environment I Γ := fun t v => env t (rename t v)

theorem Environment.pullback_extend {I : Interpretation m} (env : Environment I Δ)
    (rename : Renaming Γ Δ) {s : Ty m} (x : s.denote I.carriers) :
    (env.extend x).pullback rename.lift = (env.pullback rename).extend x := by
  funext t v
  cases v <;> rfl

theorem Term.rename_eval (I : Interpretation m) (env : Environment I Δ)
    (rename : Renaming Γ Δ) (term : Term m Γ t) :
    (term.rename rename).eval I env = term.eval I (env.pullback rename) := by
  induction term generalizing Δ with
  | «variable» => rfl
  | symbol => rfl
  | apply f x hf hx => simp only [Term.rename, Term.eval, hf, hx]
  | lambda body ih =>
    funext x
    simpa only [Term.rename, Term.eval, Environment.pullback_extend] using
      ih (env.extend x) rename.lift
  | pair x y hx hy => simp only [Term.rename, Term.eval, hx, hy]
  | first p hp => simp only [Term.rename, Term.eval, hp]
  | second p hp => simp only [Term.rename, Term.eval, hp]

def Substitution (Γ Δ : List (Ty m)) := (t : Ty m) → Variable Γ t → Term m Δ t

def Substitution.lift (substitute : Substitution Γ Δ) : Substitution (s :: Γ) (s :: Δ)
  | _, .here => .variable .here
  | _, .there v => (substitute _ v).rename (fun _ => Variable.there)

def Term.substitute : {Γ Δ : List (Ty m)} → {t : Ty m} →
    Substitution Γ Δ → Term m Γ t → Term m Δ t
  | _, _, _, substitute, .variable v => substitute _ v
  | _, _, _, _, .symbol s => .symbol s
  | _, _, _, substitute, .apply f x => .apply (f.substitute substitute) (x.substitute substitute)
  | _, _, _, substitute, .lambda body => .lambda (body.substitute substitute.lift)
  | _, _, _, substitute, .pair x y => .pair (x.substitute substitute) (y.substitute substitute)
  | _, _, _, substitute, .first p => .first (p.substitute substitute)
  | _, _, _, substitute, .second p => .second (p.substitute substitute)

def Environment.substituted {I : Interpretation m} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) : Environment I Γ :=
  fun t v => (substitute t v).eval I env

theorem Environment.substituted_extend {I : Interpretation m} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) {s : Ty m} (x : s.denote I.carriers) :
    (env.extend x).substituted substitute.lift = (env.substituted substitute).extend x := by
  funext t v
  cases v with
  | here => rfl
  | there v =>
    change ((substitute _ v).rename (fun _ => Variable.there)).eval I (env.extend x) = _
    rw [Term.rename_eval]
    rfl

theorem Term.substitute_eval (I : Interpretation m) (env : Environment I Δ)
    (substitute : Substitution Γ Δ) (term : Term m Γ t) :
    (term.substitute substitute).eval I env = term.eval I (env.substituted substitute) := by
  induction term generalizing Δ with
  | «variable» => rfl
  | symbol => rfl
  | apply f x hf hx => simp only [Term.substitute, Term.eval, hf, hx]
  | lambda body ih =>
    funext x
    simpa only [Term.substitute, Term.eval, Environment.substituted_extend] using
      ih (env.extend x) substitute.lift
  | pair x y hx hy => simp only [Term.substitute, Term.eval, hx, hy]
  | first p hp => simp only [Term.substitute, Term.eval, hp]
  | second p hp => simp only [Term.substitute, Term.eval, hp]

def Substitution.head (value : Term m Γ a) : Substitution (a :: Γ) Γ
  | _, .here => value
  | _, .there v => .variable v

theorem Term.beta_eval (I : Interpretation m) (env : Environment I Γ)
    (body : Term m (a :: Γ) b) (value : Term m Γ a) :
    (body.substitute (Substitution.head value)).eval I env =
      (.apply (.lambda body) value : Term m Γ b).eval I env := by
  rw [Term.substitute_eval]
  change body.eval I (env.substituted (Substitution.head value)) =
    body.eval I (env.extend (value.eval I env))
  congr 1
  funext t v
  cases v <;> rfl

/-- A syntax record, with no interpretation or material witness fields. -/
structure Skeleton (m : Mechanism) where
  structureType : Ty m
  expressionType : Ty m
  program : Term m [] (.arrow structureType expressionType)

/-- The common obligation grammar and an actual selected-expression body. -/
structure Profile (m : Mechanism) where
  obligations : ProfileSyntax.Skeleton
  expression : Skeleton m

structure Instance (S : Profile m) where
  interpretation : Interpretation m
  promoted : S.expression.structureType.denote interpretation.carriers

def erase : (S : Profile m) × Instance S → Profile m := fun I => I.1

/-- A typed presentation of the actual selected constructor, for every promoted
input. Domain factories prove this equation from their operations. A certificate
or source inference rule cannot be inferred from this equation alone. -/
structure Realization {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (S : Profile m) where
  interpretation : Interpretation.{u} m
  structureEquiv : B.Structure ≃ S.expression.structureType.denote interpretation.carriers
  expressionEquiv : B.Expression ≃ S.expression.expressionType.denote interpretation.carriers
  evaluates : ∀ U, S.expression.program.eval interpretation (Environment.empty interpretation)
    (structureEquiv U) = expressionEquiv (B.expression U)

def Realization.instance {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} (R : Realization B S) (U : B.Structure) :
    Instance S := ⟨R.interpretation, R.structureEquiv U⟩

def Realization.decodedExpression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} (R : Realization B S) (U : B.Structure) :
    B.Expression :=
  R.expressionEquiv.symm
    (S.expression.program.eval R.interpretation (Environment.empty R.interpretation)
      (R.structureEquiv U))

theorem Realization.decoded_expression {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} (R : Realization B S) (U : B.Structure) :
    R.decodedExpression U = B.expression U := by
  unfold decodedExpression
  rw [R.evaluates]
  exact R.expressionEquiv.symm_apply_apply _

theorem Realization.returns_iff {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} (R : Realization B S)
    (U : B.Structure) (answer : Ans0 P p) :
    B.returns (R.decodedExpression U) answer ↔ B.returns (B.expression U) answer := by
  rw [R.decoded_expression]

theorem Realization.erasure {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} (R : Realization B S) (U : B.Structure) :
    erase ⟨S, R.instance U⟩ = S := rfl

/-- Both the typed expression body and the original six conditions are checked.
The theorem input is an actual certificate, not opaque field propositions. -/
structure CertifiedRealization {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (S : Profile m) (U : B.Structure) (answer : Ans0 P p) where
  realization : Realization.{u} B S
  obligationSyntax : S.obligations = ProfileSyntax.representationSkeleton
  certificate : RepresentationProofPackage B U answer

theorem CertifiedRealization.validated {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S : Profile m} {U : B.Structure} {answer : Ans0 P p}
    (C : CertifiedRealization B S U answer) :
    (⟨ProfileSyntax.contextInterpretation B U answer⟩ :
      ProfileSyntax.Instance S.obligations).Validated := by
  rw [C.obligationSyntax]
  exact (ProfileSyntax.context_instance_validated_iff B U answer).mpr ⟨C.certificate⟩

def rootStepType : Ty .root := .arrow (.atom .state) (.atom .state)

def rootBody : Nat → Term .root [.atom .state, rootStepType] (.atom .state)
  | 0 => .variable .here
  | n + 1 => .apply (.variable (.there .here)) (rootBody n)

def rootPower (n : Nat) : Term .root [] (.arrow rootStepType rootStepType) :=
  .lambda (.lambda (rootBody n))

def coefficientProgram : Term .coefficient []
    (.arrow (.atom .promoted) (.arrow (.atom .polynomial) (.atom .base))) :=
  .lambda (.lambda
    (.apply (.symbol .coefficient)
      (.apply (.apply (.symbol .polynomialEval)
        (.apply (.apply (.symbol .add) (.apply (.symbol .embed) (.symbol .point)))
          (.variable (.there .here)))) (.variable .here))))

def orbitBody : Term .invariant [.atom .automorphism, .atom .promoted] (.atom .promoted) :=
  .apply (.apply (.symbol .action) (.variable .here)) (.variable (.there .here))

def invariantProgram : Term .invariant []
    (.arrow (.atom .promoted) (.product (.atom .promoted) (.atom .promoted))) :=
  .lambda (.pair (.apply (.symbol .orbitSum) (.lambda orbitBody))
    (.apply (.symbol .orbitProduct) (.lambda orbitBody)))

def obstructionProgram : Term .obstruction []
    (.arrow (.atom .cochain) (.product (.atom .obstruction) (.arrow (.atom .cycle) (.atom .base)))) :=
  .lambda (.pair (.apply (.symbol .quotient) (.variable .here))
    (.lambda (.apply (.apply (.symbol .period) (.variable .here))
      (.variable (.there .here)))))

def rootProfile (n : Nat) : Profile .root :=
  ⟨ProfileSyntax.representationSkeleton, ⟨rootStepType, rootStepType, rootPower n⟩⟩

def coefficientProfile : Profile .coefficient :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom .promoted, .arrow (.atom .polynomial) (.atom .base), coefficientProgram⟩⟩

def invariantProfile : Profile .invariant :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom .promoted, .product (.atom .promoted) (.atom .promoted), invariantProgram⟩⟩

def obstructionProfile : Profile .obstruction :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom .cochain, .product (.atom .obstruction) (.arrow (.atom .cycle) (.atom .base)),
      obstructionProgram⟩⟩

/-- The four concrete syntax bodies; the root canonical instance uses a square.
The registry does not assert coverage of arbitrary problems or expressions. -/
def canonicalRegistry : (m : Mechanism) → Profile m
  | .root => rootProfile 2
  | .coefficient => coefficientProfile
  | .invariant => invariantProfile
  | .obstruction => obstructionProfile

end SixBirdsSAU.Framework.MechanismSyntax
