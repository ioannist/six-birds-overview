import B2.RealizationReadback
import B2.Application

/-! B2-T8 positive comparisons. Raw meanings in Certificates are unchanged.
Every assertion has the SAME Task (and genesis has a supplied Packet).
Semantic application is not the stronger budgeted-query/evidence grade. -/
namespace B2.CertificateAtlas
open Certificates Adequacy RealizationReadback
variable {σ : Signature} {C Input Output : Type}

inductive Coordinate where
  | genesis | validity | realization | application
  deriving DecidableEq, Repr

def Holds (T : Task σ C Input Output) (p : Packet T) : Coordinate → Prop
  | .genesis => RawGenesis T p
  | .validity => RawValidity T
  | .realization => RawRealization T
  | .application => RawApplication T

/-- Positive conjunction over a declared set of coordinates. -/
def AllOf (T : Task σ C Input Output) (p : Packet T) (S : Coordinate → Prop) : Prop :=
  ∀ j, S j → Holds T p j

theorem projection (T : Task σ C Input Output) (p : Packet T)
    (S : Coordinate → Prop) (j : Coordinate) (hj : S j) :
    AllOf T p S → Holds T p j := fun h => h j hj

/-- Nonvacuous validity transported to exactly the pulled-back law scope. -/
def RuntimeValidity (T : Task σ C Input Output) : Prop :=
  (∃ c : {c : C // T.invariant c}, T.lawScope (T.decode c)) ∧
  ∀ c : {c : C // T.invariant c}, T.lawScope (T.decode c) →
    ∀ p, T.claims p → Sat T.runtime c.val p

/-- The converse uses encoder coverage, not just one initialized trajectory. -/
theorem B2_T8_validity_iff (T : Task σ C Input Output) (hr : RawRealization T) :
    RawValidity T ↔ RuntimeValidity T := by
  constructor
  · exact raw_validity_transport T hr
  · rintro ⟨⟨c,hc⟩,laws⟩
    refine ⟨⟨T.decode c,hc⟩,?_⟩
    intro x hx p hp
    obtain ⟨d,_,hd⟩ := hr.2.2.1 x
    have hscope : T.lawScope (T.decode d) := hd.symm ▸ hx
    have hs := (invariant_sat T.runtime T.presentation.system T.invariant
      (raw_closed T hr) (raw_hom T hr) d p).mp (laws d hscope p hp)
    simpa only [raw_hom,hd] using hs

/-- Readback of a successful word is a fiber statement, not an inverse on
unobserved runtime identity. Both directions retain the invariant witness. -/
theorem raw_word_fiber (T : Task σ C Input Output) (hr : RawRealization T)
    (w : List σ.Command) (c : {c : C // T.invariant c}) (q : Fin T.presentation.states) :
    run T.presentation.system w (T.decode c) = some q ↔
      ∃ d : {d : C // T.invariant d}, run T.runtime w c.val = some d.val ∧ T.decode d = q := by
  let R := restrict T.runtime T.invariant (raw_closed T hr)
  have hspec := (raw_hom T hr).word w c
  have hamb := (inclusion T.runtime T.invariant (raw_closed T hr)).word w c
  change (run R w c).map T.decode = run T.presentation.system w (T.decode c) at hspec
  change (run R w c).map Subtype.val = run T.runtime w c.val at hamb
  cases hrun : run R w c with
  | none =>
    have hs : run T.presentation.system w (T.decode c) = none := by
      simpa only [hrun,Option.map_none] using hspec.symm
    have ha : run T.runtime w c.val = none := by
      simpa only [hrun,Option.map_none] using hamb.symm
    simp [hs,ha]
  | some d =>
    have hs : run T.presentation.system w (T.decode c) = some (T.decode d) := by
      simpa only [hrun,Option.map_some] using hspec.symm
    have ha : run T.runtime w c.val = some d.val := by
      simpa only [hrun,Option.map_some] using hamb.symm
    constructor
    · intro h
      exact ⟨d,ha,Option.some.inj (hs.symm.trans h)⟩
    · rintro ⟨e,he,hq⟩
      have hv : d.val = e.val := Option.some.inj (ha.symm.trans he)
      have hde : d = e := Subtype.ext hv
      simpa only [hde,hq] using hs

/-- The output bridge must actually factor through decoded specification state.
No factor is inferred from correctness of the interpreter. -/
def OutputFactor (T : Task σ C Input Output)
    (out : Input → Fin T.presentation.states → Option Output) : Prop :=
  ∀ i (c : {c : C // T.invariant c}), T.extract i c.val = out i (T.decode c)

def SpecificationApplication (T : Task σ C Input Output)
    (out : Input → Fin T.presentation.states → Option Output) : Prop :=
  (∃ i, T.inputScope i) ∧ ∀ i, T.inputScope i →
    ∃ (c : {c : C // T.invariant c}) (q : Fin T.presentation.states),
      T.inputState i = some c.val ∧
      run T.presentation.system (T.request i) (T.decode c) = some q ∧
      out i q = some (T.target i)

/-- Faithful realization transports an independently supplied target bridge.
This is NOT R -> A or V -> A. Failed/empty inputs remain failures. -/
theorem B2_T8_application_iff (T : Task σ C Input Output) (hr : RawRealization T)
    (out : Input → Fin T.presentation.states → Option Output) (hf : OutputFactor T out) :
    RawApplication T ↔ SpecificationApplication T out := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    intro i hi
    obtain ⟨a,d,hin,ha,hw,ht⟩ := h i hi
    have hd : T.invariant d := closed_word T.runtime T.invariant (raw_closed T hr)
      (T.request i) a ha d hw
    let c : {c : C // T.invariant c} := ⟨a,ha⟩
    let e : {c : C // T.invariant c} := ⟨d,hd⟩
    refine ⟨c,T.decode e,hin,(raw_word_fiber T hr (T.request i) c (T.decode e)).mpr
      ⟨e,hw,rfl⟩,?_⟩
    exact (hf i e).symm.trans ht
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    intro i hi
    obtain ⟨c,q,hin,hw,ht⟩ := h i hi
    obtain ⟨d,hd,hq⟩ := (raw_word_fiber T hr (T.request i) c q).mp hw
    refine ⟨c.val,d.val,hin,c.property,hd,?_⟩
    have hout : out i (T.decode d) = some (T.target i) := by simpa only [hq] using ht
    exact (hf i d).trans hout

/-- Positive scopes have real inhabitants. Application yields a specification
inhabitant through the declared decoder even when realization is false. -/
theorem validity_inhabits (T : Task σ C Input Output) (h : RawValidity T) :
    Nonempty (Fin T.presentation.states) := by
  obtain ⟨x,_⟩ := h.1
  exact ⟨x⟩

theorem realization_inhabits (T : Task σ C Input Output) (h : RawRealization T) :
    Nonempty (Fin T.presentation.states) ∧ Nonempty {c : C // T.invariant c} := by
  obtain ⟨x,c,_,_,_⟩ := h.1
  exact ⟨⟨x⟩,⟨c⟩⟩

theorem application_inhabits (T : Task σ C Input Output) (h : RawApplication T) :
    Nonempty Input ∧ Nonempty {c : C // T.invariant c} ∧ Nonempty (Fin T.presentation.states) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨c,_,_,hc,_,_⟩ := h.2 i hi
  exact ⟨⟨i⟩,⟨⟨c,hc⟩⟩,⟨T.decode ⟨c,hc⟩⟩⟩

/-- Scope membership at the actual initial point is an additional hypothesis. -/
theorem initial_laws (T : Task σ C Input Output) (hr : RawRealization T)
    (hv : RawValidity T)
    (scope : ∀ x, T.initialSpec = some x → T.lawScope x) :
    ∃ c, T.initialRuntime = some c ∧ ∀ p, T.claims p → Sat T.runtime c p := by
  obtain ⟨x,c,hx,hc,heq⟩ := raw_pointed T hr
  exact ⟨c.val,hc,fun p hp => (heq p).mpr (hv.2 x (scope x hx) p hp)⟩

end B2.CertificateAtlas
