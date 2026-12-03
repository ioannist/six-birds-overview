import SixBirdsSAU.Framework.ProfileTransfer

/-!
A finite typed grammar for the representation-certificate obligations. Syntax
contains formal carrier, operation and policy names, but no material carriers,
elements, functions or proofs. Its interpretation is a separate object.

The declared selected-expression operator is abstract here. Domain-specific
expression grammars, their isomorphisms and external recognition rules remain
separate obligations; this file does not classify mechanisms by their names.
-/

namespace SixBirdsSAU.Framework.ProfileSyntax

inductive Carrier where
  | theory | instrument | problem | candidate | answer | defect
  | state | old | new | structure | expression | claim | source
  deriving DecidableEq, Repr

inductive Ty where
  | atom (carrier : Carrier)
  | arrow (domain range : Ty)
  | product (left right : Ty)
  deriving DecidableEq, Repr

def Ty.denote (carriers : Carrier → Type u) : Ty → Type u
  | .atom c => carriers c
  | .arrow a b => a.denote carriers → b.denote carriers
  | .product a b => a.denote carriers × b.denote carriers

inductive Parameter where
  | problem | promoted | answer
  deriving DecidableEq, Repr

def Parameter.type : Parameter → Ty
  | .problem => .atom .problem
  | .promoted => .atom .structure
  | .answer => .atom .answer

inductive Operator where
  | oldView | newView | selectedExpression | lowerDefect | answerDefect
  deriving DecidableEq, Repr

def Operator.type : Operator → Ty
  | .oldView => .arrow (.atom .state) (.atom .old)
  | .newView => .arrow (.atom .state) (.atom .new)
  | .selectedExpression => .arrow (.atom .structure) (.atom .expression)
  | .lowerDefect => .arrow (.atom .candidate) (.atom .defect)
  | .answerDefect => .arrow (.atom .answer) (.atom .defect)

inductive Predicate where
  | evaluation | visible | sourcePolicy | auditPolicy | nonclaim
  | representable | returns | available | permitted | claimed
  | declaredSource | usedSource | admissible | gatePass
  deriving DecidableEq, Repr

def Predicate.argument : Predicate → Ty
  | .evaluation => .atom .defect
  | .visible | .sourcePolicy | .auditPolicy | .nonclaim => .atom .answer
  | .representable | .admissible => .atom .structure
  | .returns => .product (.atom .expression) (.atom .answer)
  | .available | .permitted => .atom .claim
  | .claimed => .product (.atom .structure) (.product (.atom .answer) (.atom .claim))
  | .declaredSource => .atom .source
  | .usedSource => .product (.atom .structure) (.product (.atom .answer) (.atom .source))
  | .gatePass => .product (.atom .structure) (.atom .answer)

inductive Variable : List Ty → Ty → Type where
  | here : Variable (t :: Γ) t
  | there : Variable Γ t → Variable (s :: Γ) t

inductive Term (Γ : List Ty) : Ty → Type where
  | variable : Variable Γ t → Term Γ t
  | parameter (p : Parameter) : Term Γ p.type
  | operator (op : Operator) : Term Γ op.type
  | apply : Term Γ (.arrow a b) → Term Γ a → Term Γ b
  | pair : Term Γ a → Term Γ b → Term Γ (.product a b)

inductive Formula : List Ty → Type where
  | equal : Term Γ t → Term Γ t → Formula Γ
  | predicate (p : Predicate) : Term Γ p.argument → Formula Γ
  | conjunction : Formula Γ → Formula Γ → Formula Γ
  | implication : Formula Γ → Formula Γ → Formula Γ
  | negation : Formula Γ → Formula Γ
  | all (t : Ty) : Formula (t :: Γ) → Formula Γ
  | exists (t : Ty) : Formula (t :: Γ) → Formula Γ

structure Interpretation where
  carriers : Carrier → Type u
  parameters : (p : Parameter) → p.type.denote carriers
  operators : (op : Operator) → op.type.denote carriers
  predicates : (p : Predicate) → p.argument.denote carriers → Prop

def Environment (I : Interpretation) (Γ : List Ty) :=
  (t : Ty) → Variable Γ t → t.denote I.carriers

def Environment.empty (I : Interpretation) : Environment I [] := fun _ v => nomatch v

def Environment.extend {I : Interpretation} (env : Environment I Γ)
    (value : t.denote I.carriers) : Environment I (t :: Γ)
  | _, .here => value
  | _, .there v => env _ v

def Term.eval (I : Interpretation) (env : Environment I Γ) : Term Γ t → t.denote I.carriers
  | .variable v => env _ v
  | .parameter p => I.parameters p
  | .operator op => I.operators op
  | .apply f x => f.eval I env (x.eval I env)
  | .pair x y => (x.eval I env, y.eval I env)

def Formula.eval (I : Interpretation) (env : Environment I Γ) : Formula Γ → Prop
  | .equal x y => x.eval I env = y.eval I env
  | .predicate p x => I.predicates p (x.eval I env)
  | .conjunction p q => p.eval I env ∧ q.eval I env
  | .implication p q => p.eval I env → q.eval I env
  | .negation p => ¬ p.eval I env
  | .all _ p => ∀ x, p.eval I (env.extend x)
  | .exists _ p => ∃ x, p.eval I (env.extend x)

/-- Renaming is typed at every bound variable. -/
def Renaming (Γ Δ : List Ty) := (t : Ty) → Variable Γ t → Variable Δ t

def Renaming.lift (rename : Renaming Γ Δ) : Renaming (s :: Γ) (s :: Δ)
  | _, .here => .here
  | _, .there v => .there (rename _ v)

def Term.rename (rename : Renaming Γ Δ) : Term Γ t → Term Δ t
  | .variable v => .variable (rename _ v)
  | .parameter p => .parameter p
  | .operator op => .operator op
  | .apply f x => .apply (f.rename rename) (x.rename rename)
  | .pair x y => .pair (x.rename rename) (y.rename rename)

def Formula.rename (rename : Renaming Γ Δ) : Formula Γ → Formula Δ
  | .equal x y => .equal (x.rename rename) (y.rename rename)
  | .predicate p x => .predicate p (x.rename rename)
  | .conjunction p q => .conjunction (p.rename rename) (q.rename rename)
  | .implication p q => .implication (p.rename rename) (q.rename rename)
  | .negation p => .negation (p.rename rename)
  | .all t p => .all t (p.rename rename.lift)
  | .exists t p => .exists t (p.rename rename.lift)

def Environment.pullback {I : Interpretation} (env : Environment I Δ)
    (rename : Renaming Γ Δ) : Environment I Γ := fun t v => env t (rename t v)

theorem Term.rename_eval (I : Interpretation) (env : Environment I Δ)
    (rename : Renaming Γ Δ) (term : Term Γ t) :
    (term.rename rename).eval I env = term.eval I (env.pullback rename) := by
  induction term with
  | «variable» => rfl
  | parameter => rfl
  | operator => rfl
  | apply f x hf hx => simp only [Term.rename, Term.eval, hf, hx]
  | pair x y hx hy => simp only [Term.rename, Term.eval, hx, hy]

theorem Environment.pullback_extend {I : Interpretation} (env : Environment I Δ)
    (rename : Renaming Γ Δ) {s : Ty} (x : s.denote I.carriers) :
    (env.extend x).pullback rename.lift = (env.pullback rename).extend x := by
  funext t v
  cases v <;> rfl

theorem Formula.rename_eval (I : Interpretation) (env : Environment I Δ)
    (rename : Renaming Γ Δ) (formula : Formula Γ) :
    (formula.rename rename).eval I env ↔ formula.eval I (env.pullback rename) := by
  induction formula generalizing Δ with
  | equal x y => simp only [Formula.rename, Formula.eval, Term.rename_eval]
  | predicate p x => simp only [Formula.rename, Formula.eval, Term.rename_eval]
  | conjunction p q hp hq =>
    exact and_congr (hp _ _) (hq _ _)
  | implication p q hp hq =>
    exact imp_congr (hp _ _) (hq _ _)
  | negation p hp => exact not_congr (hp _ _)
  | all t p hp =>
    exact forall_congr' fun x => (hp (env.extend x) rename.lift).trans
      (by rw [Environment.pullback_extend])
  | «exists» t p hp =>
    exact exists_congr fun x => (hp (env.extend x) rename.lift).trans
      (by rw [Environment.pullback_extend])

def Substitution (Γ Δ : List Ty) := (t : Ty) → Variable Γ t → Term Δ t

/-- Lifting shifts old variables under a binder and retains its new variable. -/
def Substitution.lift (substitute : Substitution Γ Δ) : Substitution (s :: Γ) (s :: Δ)
  | _, .here => .variable .here
  | _, .there v => (substitute _ v).rename (fun _ => Variable.there)

def Term.substitute (substitute : Substitution Γ Δ) : Term Γ t → Term Δ t
  | .variable v => substitute _ v
  | .parameter p => .parameter p
  | .operator op => .operator op
  | .apply f x => .apply (f.substitute substitute) (x.substitute substitute)
  | .pair x y => .pair (x.substitute substitute) (y.substitute substitute)

def Formula.substitute (substitute : Substitution Γ Δ) : Formula Γ → Formula Δ
  | .equal x y => .equal (x.substitute substitute) (y.substitute substitute)
  | .predicate p x => .predicate p (x.substitute substitute)
  | .conjunction p q => .conjunction (p.substitute substitute) (q.substitute substitute)
  | .implication p q => .implication (p.substitute substitute) (q.substitute substitute)
  | .negation p => .negation (p.substitute substitute)
  | .all t p => .all t (p.substitute substitute.lift)
  | .exists t p => .exists t (p.substitute substitute.lift)

def Environment.substituted {I : Interpretation} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) : Environment I Γ :=
  fun t v => (substitute t v).eval I env

theorem Term.substitute_eval (I : Interpretation) (env : Environment I Δ)
    (substitute : Substitution Γ Δ) (term : Term Γ t) :
    (term.substitute substitute).eval I env = term.eval I (env.substituted substitute) := by
  induction term with
  | «variable» => rfl
  | parameter => rfl
  | operator => rfl
  | apply f x hf hx => simp only [Term.substitute, Term.eval, hf, hx]
  | pair x y hx hy => simp only [Term.substitute, Term.eval, hx, hy]

theorem Environment.substituted_extend {I : Interpretation} (env : Environment I Δ)
    (substitute : Substitution Γ Δ) {s : Ty} (x : s.denote I.carriers) :
    (env.extend x).substituted substitute.lift = (env.substituted substitute).extend x := by
  funext t v
  cases v with
  | here => rfl
  | there v =>
    change ((substitute _ v).rename (fun _ => Variable.there)).eval I (env.extend x) =
      (substitute _ v).eval I env
    rw [Term.rename_eval]
    rfl

theorem Formula.substitute_eval (I : Interpretation) (env : Environment I Δ)
    (substitute : Substitution Γ Δ) (formula : Formula Γ) :
    (formula.substitute substitute).eval I env ↔ formula.eval I (env.substituted substitute) := by
  induction formula generalizing Δ with
  | equal x y => simp only [Formula.substitute, Formula.eval, Term.substitute_eval]
  | predicate p x => simp only [Formula.substitute, Formula.eval, Term.substitute_eval]
  | conjunction p q hp hq => exact and_congr (hp _ _) (hq _ _)
  | implication p q hp hq => exact imp_congr (hp _ _) (hq _ _)
  | negation p hp => exact not_congr (hp _ _)
  | all t p hp =>
    exact forall_congr' fun x => (hp (env.extend x) substitute.lift).trans
      (by rw [Environment.substituted_extend])
  | «exists» t p hp =>
    exact exists_congr fun x => (hp (env.extend x) substitute.lift).trans
      (by rw [Environment.substituted_extend])

abbrev promoted (Γ : List Ty) : Term Γ (.atom .structure) := .parameter .promoted
abbrev answer (Γ : List Ty) : Term Γ (.atom .answer) := .parameter .answer

def saturation : Formula [] :=
  .all (.atom .candidate) (.negation
    (.predicate .evaluation (.apply (.operator .lowerDefect) (.variable .here))))

def strictness : Formula [] :=
  .exists (.atom .state) (.exists (.atom .state) (.conjunction
    (.equal (.apply (.operator .oldView) (.variable (.there .here)))
      (.apply (.operator .oldView) (.variable .here)))
    (.negation (.equal (.apply (.operator .newView) (.variable (.there .here)))
      (.apply (.operator .newView) (.variable .here))))))

def nonDescent : Formula [] := .negation (.predicate .representable (promoted []))

def resolution : Formula [] :=
  .conjunction (.predicate .visible (answer []))
  (.conjunction (.predicate .evaluation (.apply (.operator .answerDefect) (answer [])))
  (.conjunction (.predicate .sourcePolicy (answer []))
  (.conjunction (.predicate .auditPolicy (answer [])) (.predicate .nonclaim (answer [])))))

def claimCheck (policy : Predicate) (typed : policy.argument = .atom .claim) : Formula [] :=
  .all (.atom .claim) (.implication
    (.predicate .claimed (.pair (promoted _) (.pair (answer _) (.variable .here))))
    (.predicate policy (typed.symm ▸ .variable .here)))

def sourceCheck : Formula [] :=
  .all (.atom .source) (.implication
    (.predicate .usedSource (.pair (promoted _) (.pair (answer _) (.variable .here))))
    (.predicate .declaredSource (.variable .here)))

def audit : Formula [] :=
  .conjunction (.predicate .admissible (promoted []))
  (.conjunction (.predicate .gatePass (.pair (promoted []) (answer [])))
  (.conjunction (claimCheck .available rfl)
  (.conjunction sourceCheck (claimCheck .permitted rfl))))

def selectedExpression : Term [] (.atom .expression) :=
  .apply (.operator .selectedExpression) (promoted [])

def descent : Formula [] :=
  .conjunction (.predicate .returns (.pair selectedExpression (answer [])))
    (.conjunction resolution audit)

def nonclaim : Formula [] :=
  .conjunction (.predicate .nonclaim (answer [])) (claimCheck .permitted rfl)

def obligation : CertificateField → Formula []
  | .saturation => saturation
  | .strictness => strictness
  | .nonDescent => nonDescent
  | .descent => descent
  | .resolution => resolution
  | .audit => audit

/-- The hidden type has a formula with its own bound structure variable. -/
structure RefinedType (t : Ty) where
  condition : Formula [t]

/-- The nine source role slots are finite syntactic values, not concrete types
or unverified proposition-valued conclusions. -/
structure Skeleton where
  problem : Ty
  saturation : Formula []
  strictness : Formula []
  hidden : RefinedType (.atom .structure)
  expression : Term [] (.atom .expression)
  descent : Formula []
  resolution : Formula []
  audit : Formula []
  nonclaim : Formula []

def representationSkeleton : Skeleton where
  problem := .atom .problem
  saturation := saturation
  strictness := strictness
  hidden := ⟨.negation (.predicate .representable (.variable .here))⟩
  expression := selectedExpression
  descent := descent
  resolution := resolution
  audit := audit
  nonclaim := nonclaim

def promotedSubstitution : Substitution [.atom .structure] []
  | _, .here => promoted []
  | _, .there v => nomatch v

/-- Closing the hidden-type binder uses the very promoted structure checked
by the other fields; it is not a separate named proposition. -/
def Skeleton.fieldFormula (S : Skeleton) : CertificateField → Formula []
  | .saturation => S.saturation
  | .strictness => S.strictness
  | .nonDescent => S.hidden.condition.substitute promotedSubstitution
  | .descent => S.descent
  | .resolution => S.resolution
  | .audit => S.audit

theorem representation_field_formula (field : CertificateField) :
    representationSkeleton.fieldFormula field = obligation field := by
  cases field <;> rfl

structure Instance (S : Skeleton) where
  interpretation : Interpretation.{u}

def Instance.Validated {S : Skeleton} (C : Instance S) : Prop :=
  ∀ field, (S.fieldFormula field).eval C.interpretation (Environment.empty C.interpretation)

/-- The output has no material type, function, element or proof field. -/
def erase (C : (S : Skeleton) × Instance.{u} S) : Skeleton := C.1

def Validated (I : Interpretation) : Prop :=
  ∀ field, (obligation field).eval I (Environment.empty I)

theorem representation_instance_validated_iff (C : Instance representationSkeleton) :
    C.Validated ↔ Validated C.interpretation := by
  unfold Instance.Validated Validated
  simp only [representation_field_formula]

universe lt li prob cand ans defect src state old new str expr claim

variable {P : LowerProblemProfile.{lt, li, prob, cand, ans, defect}} {p : P.Problem}
variable (B : RepresentationContext.{src, state, lt, li, prob, cand, ans, defect,
  old, new, str, expr, claim} P p) (U : B.Structure) (a : Ans0 P p)

/-- Lift heterogeneous material universes into one interpretation universe.
The syntax itself is independent of every one of these universes. -/
def contextCarriers : Carrier → Type (max lt li prob cand ans defect src state old new str expr claim)
  | .theory => ULift.{max lt li prob cand ans defect src state old new str expr claim} P.LowerTheory
  | .instrument => ULift.{max lt li prob cand ans defect src state old new str expr claim} P.Instrument
  | .problem => ULift.{max lt li prob cand ans defect src state old new str expr claim} P.Problem
  | .candidate => ULift.{max lt li prob cand ans defect src state old new str expr claim} (Cand0 P p)
  | .answer => ULift.{max lt li prob cand ans defect src state old new str expr claim} (Ans0 P p)
  | .defect => ULift.{max lt li prob cand ans defect src state old new str expr claim} (P.Defect p)
  | .state => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.State
  | .old => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.Old
  | .new => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.New
  | .structure => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.Structure
  | .expression => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.Expression
  | .claim => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.Claim
  | .source => ULift.{max lt li prob cand ans defect src state old new str expr claim} B.Source

/-- All operator and policy meanings come from the same actual problem,
bridge, structure and returned answer. No field-truth flags are supplied. -/
def contextInterpretation : Interpretation.{max lt li prob cand ans defect src state old new str expr claim} where
  carriers := contextCarriers B
  parameters
    | .problem => ⟨p⟩
    | .promoted => ⟨U⟩
    | .answer => ⟨a⟩
  operators
    | .oldView => fun x => ⟨B.oldView x.down⟩
    | .newView => fun x => ⟨B.newView x.down⟩
    | .selectedExpression => fun x => ⟨B.expression x.down⟩
    | .lowerDefect => fun x => ⟨P.lowerDefect p x.down⟩
    | .answerDefect => fun x => ⟨P.answerDefect p x.down⟩
  predicates
    | .evaluation => fun x => P.lowerEvaluation p x.down
    | .visible => fun x => P.visibleOrBridged p x.down
    | .sourcePolicy => fun x => P.sourcePolicy p x.down
    | .auditPolicy => fun x => P.auditPolicy p x.down
    | .nonclaim => fun x => P.lowerNonclaims p x.down
    | .representable => fun x => B.lowerRepresentable x.down
    | .returns => fun x => B.returns x.1.down x.2.down
    | .available => fun x => B.available x.down
    | .permitted => fun x => B.permitted x.down
    | .claimed => fun x => B.claimed x.1.down x.2.1.down x.2.2.down
    | .declaredSource => fun x => B.declaredSources x.down
    | .usedSource => fun x => B.usedSources x.1.down x.2.1.down x.2.2.down
    | .admissible => fun x => B.admissible x.down
    | .gatePass => fun x => B.gate x.1.down x.2.down = PaperGateStatus.pass

theorem context_saturation_eval :
    saturation.eval (contextInterpretation B U a) (Environment.empty _) ↔ ProfileSaturated P p := by
  change (∀ x : ULift (Cand0 P p), ¬ P.lowerEvaluation p (P.lowerDefect p x.down)) ↔
    ∀ x : Cand0 P p, ¬ P.lowerEvaluation p (P.lowerDefect p x)
  constructor
  · intro checks x
    exact checks ⟨x⟩
  · intro checks x
    exact checks x.down

theorem context_strictness_eval :
    strictness.eval (contextInterpretation B U a) (Environment.empty _) ↔
      Strict B.oldView B.newView := by
  change (∃ x y : ULift B.State,
    (ULift.up (B.oldView x.down) : ULift B.Old) = ULift.up (B.oldView y.down) ∧
    (ULift.up (B.newView x.down) : ULift B.New) ≠ ULift.up (B.newView y.down)) ↔
      ∃ x y, B.oldView x = B.oldView y ∧ B.newView x ≠ B.newView y
  constructor
  · rintro ⟨x, y, same, different⟩
    exact ⟨x.down, y.down, congrArg ULift.down same,
      fun equal => different (congrArg ULift.up equal)⟩
  · rintro ⟨x, y, same, different⟩
    exact ⟨⟨x⟩, ⟨y⟩, congrArg ULift.up same,
      fun equal => different (congrArg ULift.down equal)⟩

theorem context_nonDescent_eval :
    nonDescent.eval (contextInterpretation B U a) (Environment.empty _) ↔
      ¬ B.lowerRepresentable U := Iff.rfl

theorem context_resolution_eval :
    resolution.eval (contextInterpretation B U a) (Environment.empty _) ↔
      ProfileAcceptedAnswer P p a := Iff.rfl

theorem context_audit_eval :
    audit.eval (contextInterpretation B U a) (Environment.empty _) ↔ B.AuditPasses U a := by
  change (B.admissible U ∧ B.gate U a = PaperGateStatus.pass ∧
    (∀ c : ULift B.Claim, B.claimed U a c.down → B.available c.down) ∧
    (∀ s : ULift B.Source, B.usedSources U a s.down → B.declaredSources s.down) ∧
    (∀ c : ULift B.Claim, B.claimed U a c.down → B.permitted c.down)) ↔
      B.AuditPasses U a
  constructor
  · rintro ⟨admissible, gate, available, sources, permitted⟩
    exact ⟨admissible, gate, fun c => available ⟨c⟩,
      fun s => sources ⟨s⟩, fun c => permitted ⟨c⟩⟩
  · rintro ⟨admissible, gate, available, sources, permitted⟩
    exact ⟨admissible, gate, fun c => available c.down,
      fun s => sources s.down, fun c => permitted c.down⟩

theorem context_descent_eval :
    descent.eval (contextInterpretation B U a) (Environment.empty _) ↔ B.AuditedReturn U a := by
  change (B.returns (B.expression U) a ∧
    resolution.eval (contextInterpretation B U a) (Environment.empty _) ∧
    audit.eval (contextInterpretation B U a) (Environment.empty _)) ↔ B.AuditedReturn U a
  rw [context_resolution_eval, context_audit_eval]
  rfl

theorem context_nonclaim_eval :
    nonclaim.eval (contextInterpretation B U a) (Environment.empty _) ↔
      P.lowerNonclaims p a ∧ NoOverreading B.permitted (B.claimed U a) := by
  change (P.lowerNonclaims p a ∧
    (∀ c : ULift B.Claim, B.claimed U a c.down → B.permitted c.down)) ↔ _
  constructor
  · rintro ⟨nonclaim, checks⟩
    exact ⟨nonclaim, fun c => checks ⟨c⟩⟩
  · rintro ⟨nonclaim, checks⟩
    exact ⟨nonclaim, fun c => checks c.down⟩

theorem context_obligation_eval (field : CertificateField) :
    (obligation field).eval (contextInterpretation B U a) (Environment.empty _) ↔
      B.FieldPasses U a field := by
  cases field
  · exact context_saturation_eval B U a
  · exact context_strictness_eval B U a
  · exact context_nonDescent_eval B U a
  · exact context_descent_eval B U a
  · exact context_resolution_eval B U a
  · exact context_audit_eval B U a

/-- Validation of this fixed syntactic grammar is exactly the original
mathematical six-field certificate, with every material parameter preserved. -/
theorem context_validated_iff :
    Validated (contextInterpretation B U a) ↔ RepresentationSAU B U a := by
  rw [representation_iff_all_fields]
  change (∀ field, (obligation field).eval (contextInterpretation B U a) (Environment.empty _)) ↔
    ∀ field, B.FieldPasses U a field
  exact forall_congr' (context_obligation_eval B U a)

def contextInstance : Instance representationSkeleton := ⟨contextInterpretation B U a⟩

theorem context_instance_validated_iff :
    (contextInstance B U a).Validated ↔ RepresentationSAU B U a :=
  (representation_instance_validated_iff _).trans (context_validated_iff B U a)

/-- The selected formal expression evaluates to the actual expression at the
same promoted structure, rather than an unrelated scalar answer. -/
theorem context_expression_eval :
    selectedExpression.eval (contextInterpretation B U a) (Environment.empty _) =
      ULift.up (B.expression U) := rfl

theorem context_hidden_type_eval (v : B.Structure) :
    representationSkeleton.hidden.condition.eval (contextInterpretation B U a)
      ((Environment.empty _).extend (t := .atom .structure) (ULift.up v)) ↔
      ¬ B.lowerRepresentable v := Iff.rfl

/-- Validation also populates the ninth nonclaim slot, which is checked on the
same returned answer and claimed content as the six certificate fields. -/
theorem validated_nonclaim (checked : Validated (contextInterpretation B U a)) :
    nonclaim.eval (contextInterpretation B U a) (Environment.empty _) := by
  obtain ⟨W⟩ := (context_validated_iff B U a).mp checked
  apply (context_nonclaim_eval B U a).mpr
  exact ⟨W.resolution.2.2.2.2, W.audit.2.2.2.2⟩

/-- A concrete proof package interprets every formula in the fixed grammar. -/
theorem certificate_validates_syntax (W : RepresentationProofPackage B U a) :
    Validated (contextInterpretation B U a) :=
  (context_validated_iff B U a).mpr ⟨W⟩

/-- The restated grammar reconstructs a certificate at the original problem.
No proof is taken from a source instance with the same erased skeleton. -/
theorem syntax_validation_sound (checked : Validated (contextInterpretation B U a)) :
    RepresentationSAU B U a ∧ RepresentationUseful B := by
  have certificate := (context_validated_iff B U a).mp checked
  exact ⟨certificate, U, a, certificate⟩

theorem context_erasure :
    erase ⟨representationSkeleton, contextInstance B U a⟩ = representationSkeleton := rfl

/-- Identical erased syntax still requires the target's own validation. -/
theorem target_failure_blocks_syntax (field : CertificateField)
    (failure : ¬ B.FieldPasses U a field) :
    ¬ Validated (contextInterpretation B U a) := by
  intro checked
  exact failure ((context_obligation_eval B U a field).mp (checked field))

/-- Merely retaining the expression and returned answer cannot validate an
instance whose actual old/new comparison maps have no split pair. -/
theorem non_strict_target_blocks_syntax (nonStrict : ¬ Strict B.oldView B.newView) :
    ¬ Validated (contextInterpretation B U a) := by
  intro checked
  exact nonStrict ((context_strictness_eval B U a).mp (checked .strictness))

/-- Optional evidence proves the interpreted formula, rather than merely
declaring a field name present. -/
structure Submission (I : Interpretation) where
  evidence : (field : CertificateField) →
    Option (PLift ((obligation field).eval I (Environment.empty I)))

def Submission.Validated {I : Interpretation} (submission : Submission I) : Prop :=
  ∀ field, (submission.evidence field).isSome = true

def encodeSubmission (submission : SubmittedCertificate B U a) :
    Submission (contextInterpretation B U a) where
  evidence field := (submission.evidence field).map fun proof =>
    ⟨(context_obligation_eval B U a field).mpr proof.down⟩

theorem encoded_evidence_presence (submission : SubmittedCertificate B U a)
    (field : CertificateField) :
    ((encodeSubmission B U a submission).evidence field).isSome =
      (submission.evidence field).isSome := by
  simp [encodeSubmission]

/-- Encoding preserves the submitted package, including all absent fields. -/
theorem encoded_submission_validated_iff (submission : SubmittedCertificate B U a) :
    (encodeSubmission B U a submission).Validated ↔ submission.Validated := by
  unfold Submission.Validated SubmittedCertificate.Validated
  simp only [encoded_evidence_presence]

theorem encoded_submission_sound (submission : SubmittedCertificate B U a)
    (checked : (encodeSubmission B U a submission).Validated) : RepresentationSAU B U a := by
  apply submitted_validated_implies_certificate B U a submission
  exact (encoded_submission_validated_iff B U a submission).mp checked

theorem empty_submission_unvalidated :
    ¬ (encodeSubmission B U a (emptySubmission B U a)).Validated := by
  intro checked
  have present := (encoded_submission_validated_iff B U a _).mp checked .saturation
  change false = true at present
  cases present

end SixBirdsSAU.Framework.ProfileSyntax
