import SixBirdsSAU.Framework.SignaturePresentation

/-!
Finite sort and primitive bijections act on the full typed expression grammar.
Type compatibility is checked symbolically. Material interpretation maps live
separately and must commute with every primitive. The evaluation theorem checks
all constructors and binders, before transporting an original realization.
-/

namespace SixBirdsSAU.Framework.SignatureSyntax

open SignaturePresentation

universe u

def Ty.map (f : Fin n → Fin m) : Ty n → Ty m
  | .atom s => .atom (f s)
  | .arrow a b => .arrow (a.map f) (b.map f)
  | .product a b => .product (a.map f) (b.map f)

def Ty.mapEquiv (f : Fin n → Fin m) {A : Fin n → Type u} {B : Fin m → Type u}
    (c : ∀ s, A s ≃ B (f s)) : (t : Ty n) → t.denote A ≃ (t.map f).denote B
  | .atom s => c s
  | .arrow a b => Equiv.arrowCongr (a.mapEquiv f c) (b.mapEquiv f c)
  | .product a b => Equiv.prodCongr (a.mapEquiv f c) (b.mapEquiv f c)

/-- Pure finite signature data; no carriers or mathematical functions. -/
structure Relabelling (S T : Signature) where
  sorts : Fin S.sortCount ≃ Fin T.sortCount
  primitives : Fin S.primitiveCount ≃ Fin T.primitiveCount
  typed : ∀ p, (S.primitiveType p).map sorts = T.primitiveType (primitives p)

theorem Ty.map_id (t : Ty n) : t.map id = t := by
  induction t with
  | atom => rfl
  | arrow a b ha hb => simp only [Ty.map, ha, hb]
  | product a b ha hb => simp only [Ty.map, ha, hb]

theorem Ty.map_comp (f : Fin n → Fin m) (g : Fin m → Fin k) (t : Ty n) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | atom => rfl
  | arrow a b ha hb => simp only [Ty.map, ha, hb]
  | product a b ha hb => simp only [Ty.map, ha, hb]

theorem Ty.map_inverse (e : Fin n ≃ Fin m) (t : Ty n) :
    (t.map e).map e.symm = t := by
  induction t with
  | atom => simp only [Ty.map, Equiv.symm_apply_apply]
  | arrow a b ha hb => simp only [Ty.map, ha, hb]
  | product a b ha hb => simp only [Ty.map, ha, hb]

def Relabelling.refl (S : Signature) : Relabelling S S :=
  ⟨Equiv.refl _, Equiv.refl _, fun p => Ty.map_id (S.primitiveType p)⟩

def Relabelling.symm {S T : Signature} (r : Relabelling S T) : Relabelling T S where
  sorts := r.sorts.symm
  primitives := r.primitives.symm
  typed := by
    intro p
    have h := congrArg (Ty.map r.sorts.symm) (r.typed (r.primitives.symm p))
    simpa only [Ty.map_inverse, Equiv.apply_symm_apply] using h.symm

def Relabelling.trans {S T W : Signature} (r : Relabelling S T)
    (s : Relabelling T W) : Relabelling S W where
  sorts := r.sorts.trans s.sorts
  primitives := r.primitives.trans s.primitives
  typed := by
    intro p
    change (S.primitiveType p).map (s.sorts ∘ r.sorts) = _
    rw [← Ty.map_comp, r.typed, s.typed]
    rfl

def Variable.map (f : Fin n → Fin m) : Variable Γ t → Variable (Γ.map (Ty.map f)) (t.map f)
  | .here => .here
  | .there v => .there (v.map f)

def Term.retype {Sig : Signature} {Γ : List (Ty Sig.sortCount)} {t s : Ty Sig.sortCount}
    (h : t = s) (term : Term Sig Γ t) : Term Sig Γ s := h ▸ term

theorem Term.retype_eval {Sig : Signature} {Γ : List (Ty Sig.sortCount)} {t s : Ty Sig.sortCount}
    (I : Interpretation Sig) (env : Environment I Γ) (h : t = s) (term : Term Sig Γ t) :
    (term.retype h).eval I env = cast (congrArg (Ty.denote I.carriers) h) (term.eval I env) := by
  cases h
  rfl

def Term.map {S T : Signature} (r : Relabelling S T) :
    {Γ : List (Ty S.sortCount)} → {t : Ty S.sortCount} →
    Term S Γ t → Term T (Γ.map (Ty.map r.sorts)) (t.map r.sorts)
  | _, _, .variable v => .variable (v.map r.sorts)
  | _, _, .primitive p => (Term.primitive (r.primitives p)).retype (r.typed p).symm
  | _, _, .apply f x => .apply (f.map r) (x.map r)
  | _, _, .lambda body => .lambda (body.map r)
  | _, _, .pair x y => .pair (x.map r) (y.map r)
  | _, _, .first p => .first (p.map r)
  | _, _, .second p => .second (p.map r)

/-- Actual interpretation compatibility, including the whole primitive table. -/
structure Semantics {S T : Signature} (r : Relabelling S T)
    (I : Interpretation.{u} S) (J : Interpretation.{u} T) where
  carriers : ∀ s, I.carriers s ≃ J.carriers (r.sorts s)
  operations : ∀ p,
    (Ty.mapEquiv r.sorts carriers (S.primitiveType p)) (I.primitives p) =
      cast (congrArg (Ty.denote J.carriers) (r.typed p).symm) (J.primitives (r.primitives p))

def Semantics.typeEquiv {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) (t : Ty S.sortCount) :=
  t.mapEquiv r.sorts e.carriers

def Relabelling.carriers {S T : Signature} (r : Relabelling S T)
    (I : Interpretation.{u} S) : Fin T.sortCount → Type u :=
  fun s => I.carriers (r.sorts.symm s)

def Relabelling.sortEquiv {S T : Signature} (r : Relabelling S T)
    (I : Interpretation S) (s : Fin S.sortCount) : I.carriers s ≃ r.carriers I (r.sorts s) :=
  Equiv.cast (congrArg I.carriers (r.sorts.symm_apply_apply s).symm)

/-- Reindex the actual carriers and every operation; primitive type casts are
derived from the checked signature bijection, not supplied evaluation laws. -/
def Relabelling.interpretation {S T : Signature} (r : Relabelling S T)
    (I : Interpretation S) : Interpretation T where
  carriers := r.carriers I
  primitives := fun p =>
    cast (congrArg (Ty.denote (r.carriers I))
      ((r.typed (r.primitives.symm p)).trans
        (congrArg T.primitiveType (r.primitives.apply_symm_apply p))))
      (Ty.mapEquiv r.sorts (r.sortEquiv I) (S.primitiveType (r.primitives.symm p))
        (I.primitives (r.primitives.symm p)))

theorem cast_dependent_apply {A : Type} {F : A → Type u} {a b : A}
    (h : a = b) (f : ∀ x, F x) : cast (congrArg F h) (f a) = f b := by
  cases h
  rfl

def Relabelling.semantics {S T : Signature} (r : Relabelling S T)
    (I : Interpretation S) : Semantics r I (r.interpretation I) where
  carriers := r.sortEquiv I
  operations := by
    intro p
    simp only [Relabelling.interpretation, cast_cast]
    exact (cast_dependent_apply (r.primitives.symm_apply_apply p)
      (fun q => Ty.mapEquiv r.sorts (r.sortEquiv I) (S.primitiveType q)
        (I.primitives q))).symm

/-- Restriction of any target interpretation along the formal bijection. -/
def Relabelling.pullInterpretation {S T : Signature} (r : Relabelling S T)
    (J : Interpretation T) : Interpretation S where
  carriers := fun s => J.carriers (r.sorts s)
  primitives := fun p =>
    (Ty.mapEquiv r.sorts (fun _ => Equiv.refl _) (S.primitiveType p)).symm
      (cast (congrArg (Ty.denote J.carriers) (r.typed p).symm) (J.primitives (r.primitives p)))

def Relabelling.pullSemantics {S T : Signature} (r : Relabelling S T)
    (J : Interpretation T) : Semantics r (r.pullInterpretation J) J where
  carriers := fun _ => Equiv.refl _
  operations := by
    intro p
    exact Equiv.apply_symm_apply _ _

def Environment.Related {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J)
    {Γ : List (Ty S.sortCount)}
    (env : Environment I Γ) (env' : Environment J (Γ.map (Ty.map r.sorts))) : Prop :=
  ∀ t v, e.typeEquiv t (env t v) = env' (t.map r.sorts) (v.map r.sorts)

theorem Environment.related_empty {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) :
    Environment.Related e (Environment.empty I) (Environment.empty J) := by
  intro t v
  nomatch v

theorem Environment.Related.extend {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} {e : Semantics r I J}
    {Γ : List (Ty S.sortCount)}
    {env : Environment I Γ} {env' : Environment J (Γ.map (Ty.map r.sorts))}
    (h : Environment.Related e env env') {t : Ty S.sortCount} (x : t.denote I.carriers) :
    Environment.Related e (env.extend x) (env'.extend (e.typeEquiv t x)) := by
  intro s v
  cases v with
  | here => rfl
  | there v => exact h _ v

def Environment.transport {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) :
    {Γ : List (Ty S.sortCount)} → Environment I Γ → Environment J (Γ.map (Ty.map r.sorts))
  | [], _ => Environment.empty J
  | t :: _, env =>
    (Environment.transport e (fun s v => env s (.there v))).extend
      (e.typeEquiv t (env t .here))

def Environment.pull {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) :
    {Γ : List (Ty S.sortCount)} → Environment J (Γ.map (Ty.map r.sorts)) → Environment I Γ
  | [], _ => Environment.empty I
  | t :: _, env' =>
    (Environment.pull e (fun s v => env' s (.there v))).extend
      ((e.typeEquiv t).symm (env' (t.map r.sorts) .here))

theorem Environment.transport_related {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J)
    {Γ : List (Ty S.sortCount)} (env : Environment I Γ) :
    Environment.Related e env (Environment.transport e env) := by
  induction Γ with
  | nil => intro t v; nomatch v
  | cons s Γ ih =>
    intro t v
    cases v with
    | here => rfl
    | there v => exact ih (fun t v => env t (.there v)) _ v

theorem Environment.pull_related {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J)
    {Γ : List (Ty S.sortCount)} (env' : Environment J (Γ.map (Ty.map r.sorts))) :
    Environment.Related e (Environment.pull e env') env' := by
  induction Γ with
  | nil => intro t v; nomatch v
  | cons s Γ ih =>
    intro t v
    cases v with
    | here => exact Equiv.apply_symm_apply _ _
    | there v => exact ih (fun t v => env' t (.there v)) _ v

theorem Term.map_eval {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J)
    {Γ : List (Ty S.sortCount)} {t : Ty S.sortCount} (term : Term S Γ t)
    (env : Environment I Γ) (env' : Environment J (Γ.map (Ty.map r.sorts)))
    (related : Environment.Related e env env') :
    (term.map r).eval J env' = e.typeEquiv t (term.eval I env) := by
  induction term with
  | «variable» v => exact (related _ v).symm
  | primitive p =>
    rw [Term.map, Term.retype_eval]
    exact (e.operations p).symm
  | apply f x hf hx =>
    simp only [Term.map, Term.eval, hf env env' related, hx env env' related]
    change e.typeEquiv _ (f.eval I env ((e.typeEquiv _).symm
      (e.typeEquiv _ (x.eval I env)))) = e.typeEquiv _ (f.eval I env (x.eval I env))
    rw [Equiv.symm_apply_apply]
  | lambda body ih =>
    funext y
    let x := (e.typeEquiv _).symm y
    have h := ih (env.extend x) (env'.extend (e.typeEquiv _ x)) (related.extend x)
    change (body.map r).eval J (env'.extend y) =
      e.typeEquiv _ (body.eval I (env.extend x))
    simpa only [x, Equiv.apply_symm_apply] using h
  | pair x y hx hy =>
    simp only [Term.map, Term.eval, hx env env' related, hy env env' related]
    rfl
  | first p hp =>
    have h := congrArg Prod.fst (hp env env' related)
    exact h
  | second p hp =>
    have h := congrArg Prod.snd (hp env env' related)
    exact h

def Equation.map {S T : Signature} (r : Relabelling S T) (law : Equation S) : Equation T :=
  ⟨law.context.map (Ty.map r.sorts), law.type.map r.sorts, law.left.map r, law.right.map r⟩

theorem Equation.holds_map_iff {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) (law : Equation S) :
    (law.map r).Holds J ↔ law.Holds I := by
  constructor
  · intro holds env
    have h := holds (Environment.transport e env)
    have hl := law.left.map_eval e env _ (Environment.transport_related e env)
    have hr := law.right.map_eval e env _ (Environment.transport_related e env)
    change (law.left.map r).eval J _ = (law.right.map r).eval J _ at h
    rw [hl, hr] at h
    exact (e.typeEquiv law.type).injective h
  · intro holds env'
    have related := Environment.pull_related e env'
    change (law.left.map r).eval J env' = (law.right.map r).eval J env'
    rw [law.left.map_eval e _ _ related, law.right.map_eval e _ _ related, holds]

def Theory.map {S T : Signature} (r : Relabelling S T) (laws : List (Equation S)) : Theory :=
  ⟨T, laws.map (Equation.map r)⟩

theorem Theory.models_map_iff {S T : Signature} {r : Relabelling S T}
    {I : Interpretation S} {J : Interpretation T} (e : Semantics r I J) (laws : List (Equation S)) :
    (Theory.map r laws).Models J ↔ ∀ law ∈ laws, law.Holds I := by
  constructor
  · intro holds law member
    exact (law.holds_map_iff e).mp
      (holds (law.map r) (List.mem_map.mpr ⟨law, member, rfl⟩))
  · intro holds law member
    change law ∈ laws.map (Equation.map r) at member
    obtain ⟨source, inSource, equal⟩ := List.mem_map.mp member
    subst law
    exact (source.holds_map_iff e).mpr (holds source inSource)

def Relabelling.profile {S T : Signature} (r : Relabelling S T)
    (P : SignatureSyntax.Profile S) : SignatureSyntax.Profile T :=
  ⟨P.obligations, ⟨P.expression.structureType.map r.sorts,
    P.expression.expressionType.map r.sorts, P.expression.program.map r⟩⟩

def Semantics.transportRealization {S T : Signature} {r : Relabelling S T}
    {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
    {Q : SignatureSyntax.Profile S} (R : Realization B Q) (J : Interpretation T)
    (e : Semantics r R.interpretation J) : Realization B (r.profile Q) where
  interpretation := J
  structureEquiv := R.structureEquiv.trans (e.typeEquiv Q.expression.structureType)
  expressionEquiv := R.expressionEquiv.trans (e.typeEquiv Q.expression.expressionType)
  evaluates := by
    intro U
    have h := Term.map_eval e Q.expression.program (Environment.empty _) (Environment.empty _)
      (Environment.related_empty e)
    have applied := congrArg (fun f => f (e.typeEquiv _ (R.structureEquiv U))) h
    change (Q.expression.program.map r).eval J (Environment.empty _)
      (e.typeEquiv _ (R.structureEquiv U)) = e.typeEquiv _
        (Q.expression.program.eval R.interpretation (Environment.empty _)
          ((e.typeEquiv _).symm (e.typeEquiv _ (R.structureEquiv U)))) at applied
    rw [Equiv.symm_apply_apply, R.evaluates] at applied
    exact applied

def Relabelling.transportRealization {S T : Signature} (r : Relabelling S T)
    {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
    {Q : SignatureSyntax.Profile S} (R : Realization B Q) : Realization B (r.profile Q) :=
  Semantics.transportRealization R (r.interpretation R.interpretation)
    (r.semantics R.interpretation)

/-- Reverse realization transport uses a derived pullback interpretation and
the same evaluation theorem; no inverse constructor law is assumed. -/
def Relabelling.pullRealization {S T : Signature} (r : Relabelling S T)
    {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
    {Q : SignatureSyntax.Profile S} (R : Realization B (r.profile Q)) : Realization B Q where
  interpretation := r.pullInterpretation R.interpretation
  structureEquiv := R.structureEquiv.trans
    ((r.pullSemantics R.interpretation).typeEquiv Q.expression.structureType).symm
  expressionEquiv := R.expressionEquiv.trans
    ((r.pullSemantics R.interpretation).typeEquiv Q.expression.expressionType).symm
  evaluates := by
    intro U
    let e := r.pullSemantics R.interpretation
    apply (e.typeEquiv Q.expression.expressionType).injective
    have h := Term.map_eval e Q.expression.program (Environment.empty _) (Environment.empty _)
      (Environment.related_empty e)
    have applied := congrArg (fun f => f (R.structureEquiv U)) h
    change (Q.expression.program.map r).eval R.interpretation (Environment.empty _)
      (R.structureEquiv U) = e.typeEquiv _ (Q.expression.program.eval _ (Environment.empty _)
        ((e.typeEquiv _).symm (R.structureEquiv U))) at applied
    have constructorEquation := R.evaluates U
    change (Q.expression.program.map r).eval R.interpretation (Environment.empty _)
      (R.structureEquiv U) = R.expressionEquiv (B.expression U) at constructorEquation
    rw [constructorEquation] at applied
    change e.typeEquiv _ (Q.expression.program.eval _ (Environment.empty _)
      ((e.typeEquiv _).symm (R.structureEquiv U))) =
      e.typeEquiv _ ((e.typeEquiv _).symm (R.expressionEquiv (B.expression U)))
    rw [Equiv.apply_symm_apply]
    exact applied.symm

def Relabelling.transportCertificate {S T : Signature} (r : Relabelling S T)
    {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
    {Q : SignatureSyntax.Profile S} {U : B.Structure} {answer : Ans0 P p}
    (C : CertifiedRealization B Q U answer) : CertifiedRealization B (r.profile Q) U answer :=
  ⟨r.transportRealization C.realization, C.obligationSyntax, C.certificate⟩

def Relabelling.transportFamily {S T : Signature} (r : Relabelling S T)
    {schema : ProfileTransfer.Schema} {Q : SignatureSyntax.Profile S}
    (F : Family schema Q) : Family schema (r.profile Q) :=
  ⟨fun material => r.transportRealization (F.realizations material), F.obligationSyntax⟩

def Relabelling.transportCandidate {S T : Signature} (r : Relabelling S T)
    (C : Candidate S) : Candidate T :=
  ⟨r.profile C.skeleton, C.schema, r.transportFamily C.typing, C.raw⟩

theorem relabelled_validation_iff {S T : Signature} (r : Relabelling S T) (C : Candidate S) :
    (r.transportCandidate C).raw.Validated ↔ C.raw.Validated := Iff.rfl

theorem relabelled_presence {S T : Signature} (r : Relabelling S T) (C : Candidate S)
    (field : CertificateField) :
    ((r.transportCandidate C).raw.submission.evidence field).isSome =
      (C.raw.submission.evidence field).isSome := rfl

theorem relabelled_returns_iff {S T : Signature} (r : Relabelling S T)
    {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
    {Q : SignatureSyntax.Profile S} (R : Realization B Q) (U : B.Structure) (answer : Ans0 P p) :
    B.returns ((r.transportRealization R).decodedExpression U) answer ↔
      B.returns (R.decodedExpression U) answer := by
  rw [Realization.decoded_expression, Realization.decoded_expression]

/-- Reversible, material-free presentation steps. Equivalence closure supplies
inverse and composition without presuming that every typed skeleton isomorphism
has already been classified by these generators. -/
inductive Presentation : ErasedProfile → ErasedProfile → Type (u + 1) where
  | refl (P : ErasedProfile) : Presentation P P
  | same {Sig : Signature} (P Q : SignatureSyntax.Profile Sig)
      (e : Iso.{u} P Q) : Presentation ⟨Sig, P⟩ ⟨Sig, Q⟩
  | relabel {S T : Signature} (r : Relabelling S T) (P : SignatureSyntax.Profile S) :
      Presentation ⟨S, P⟩ ⟨T, r.profile P⟩
  | symm : Presentation P Q → Presentation Q P
  | trans : Presentation P Q → Presentation Q W → Presentation P W

def Presentation.obligations : Presentation.{u} P Q → P.profile.obligations = Q.profile.obligations
  | .refl _ => rfl
  | .same _ _ e => e.obligations
  | .relabel _ _ => rfl
  | .symm e => e.obligations.symm
  | .trans e f => e.obligations.trans f.obligations

def Presentation.realizationMaps {P Q : ErasedProfile} {L : LowerProblemProfile}
    {p : L.Problem} (B : RepresentationContext L p) : Presentation.{u} P Q →
    (Realization.{u} B P.profile → Realization.{u} B Q.profile) ×
    (Realization.{u} B Q.profile → Realization.{u} B P.profile)
  | .refl _ => ⟨id, id⟩
  | .same _ _ e => ⟨e.transportRealization, e.symm.transportRealization⟩
  | .relabel r _ => ⟨r.transportRealization, r.pullRealization⟩
  | .symm e => ⟨(e.realizationMaps B).2, (e.realizationMaps B).1⟩
  | .trans e f =>
    ⟨(f.realizationMaps B).1 ∘ (e.realizationMaps B).1,
      (e.realizationMaps B).2 ∘ (f.realizationMaps B).2⟩

def Presentation.transportRealization {P Q : ErasedProfile} {L : LowerProblemProfile}
    {p : L.Problem} {B : RepresentationContext L p} (e : Presentation.{u} P Q)
    (R : Realization.{u} B P.profile) : Realization.{u} B Q.profile :=
  (e.realizationMaps B).1 R

def Presentation.transportCertificate {P Q : ErasedProfile} {L : LowerProblemProfile}
    {p : L.Problem} {B : RepresentationContext L p} (e : Presentation.{u} P Q)
    {U : B.Structure} {answer : Ans0 L p} (C : CertifiedRealization.{u} B P.profile U answer) :
    CertifiedRealization.{u} B Q.profile U answer :=
  ⟨e.transportRealization C.realization, e.obligations.symm.trans C.obligationSyntax, C.certificate⟩

def Presentation.transportFamily {P Q : ErasedProfile} {schema : ProfileTransfer.Schema}
    (e : Presentation.{u} P Q) (F : Family.{u} schema P.profile) : Family.{u} schema Q.profile :=
  ⟨fun material => e.transportRealization (F.realizations material),
    e.obligations.symm.trans F.obligationSyntax⟩

def ErasedEquivalent (P Q : ErasedProfile) : Prop := Nonempty (Presentation.{u} P Q)

theorem erased_equivalent_refl (P : ErasedProfile) : ErasedEquivalent.{u} P P := ⟨.refl P⟩

theorem erased_equivalent_symm {P Q : ErasedProfile} (h : ErasedEquivalent.{u} P Q) :
    ErasedEquivalent.{u} Q P := h.map Presentation.symm

theorem erased_equivalent_trans {P Q W : ErasedProfile}
    (h : ErasedEquivalent.{u} P Q) (k : ErasedEquivalent.{u} Q W) : ErasedEquivalent.{u} P W := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  exact ⟨e.trans f⟩

def CandidatesEquivalent {S T : Signature} (C : Candidate.{u} S) (D : Candidate.{u} T) : Prop :=
  ErasedEquivalent.{u} (eraseCandidate C) (eraseCandidate D)

theorem candidates_equivalent_refl (C : Candidate.{u} S) : CandidatesEquivalent C C :=
  erased_equivalent_refl _

theorem candidates_equivalent_symm {C : Candidate.{u} S} {D : Candidate.{u} T}
    (h : CandidatesEquivalent C D) : CandidatesEquivalent D C := erased_equivalent_symm h

theorem candidates_equivalent_trans {C : Candidate.{u} S} {D : Candidate.{u} T} {E : Candidate.{u} W}
    (h : CandidatesEquivalent C D) (k : CandidatesEquivalent D E) : CandidatesEquivalent C E :=
  erased_equivalent_trans h k

theorem candidates_equivalent_relabel {S T : Signature} (r : Relabelling S T) (C : Candidate.{u} S) :
    CandidatesEquivalent C (r.transportCandidate C) := ⟨.relabel r C.skeleton⟩

theorem presentation_returns_iff {P Q : ErasedProfile} {L : LowerProblemProfile}
    {p : L.Problem} {B : RepresentationContext L p} (e : Presentation.{u} P Q)
    (R : Realization.{u} B P.profile) (U : B.Structure) (answer : Ans0 L p) :
    B.returns ((e.transportRealization R).decodedExpression U) answer ↔
      B.returns (R.decodedExpression U) answer := by
  rw [Realization.decoded_expression, Realization.decoded_expression]

theorem presentation_certificate_unchanged {P Q : ErasedProfile} {L : LowerProblemProfile}
    {p : L.Problem} {B : RepresentationContext L p} (e : Presentation.{u} P Q)
    {U : B.Structure} {answer : Ans0 L p} (C : CertifiedRealization.{u} B P.profile U answer) :
    (e.transportCertificate C).certificate = C.certificate := rfl

theorem presentation_presence {P Q : ErasedProfile} {schema : ProfileTransfer.Schema}
    (e : Presentation.{u} P Q) (F : Family.{u} schema P.profile)
    (C : ProfileTransfer.RawInstance schema) (field : CertificateField) :
    (((e.transportFamily F).submission C).evidence field).isSome =
      ((F.submission C).evidence field).isSome := rfl

theorem presentation_validation_iff {P Q : ErasedProfile} {schema : ProfileTransfer.Schema}
    (e : Presentation.{u} P Q) (F : Family.{u} schema P.profile)
    (C : ProfileTransfer.RawInstance schema) :
    ((e.transportFamily F).submission C).Validated ↔ (F.submission C).Validated := Iff.rfl

end SixBirdsSAU.Framework.SignatureSyntax
