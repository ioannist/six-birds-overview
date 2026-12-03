import B2.Adequacy
import B2.Certificates

/-! Compatibility with the Phase 1 raw certificate meanings. These are genuine
conditional consequences of RawRealization, not a new normalizer, inferred
occurrence, or an assertion that every arbitrary Task is realized. Phase 4 must
bind its Task to the actual constructed code/environment from Reciprocity. -/
namespace B2.RealizationReadback
open Adequacy Certificates
variable {σ : Signature} {C Input Output : Type}

/-- The existing raw local clause already demands invariant preservation. -/
theorem raw_closed (T : Task σ C Input Output) (h : RawRealization T) :
    Closed T.runtime T.invariant := by
  intro a x hx y hy
  have agreement := h.2.2.2.1 a ⟨x,hx⟩
  have result : ∃ hi : T.invariant y,
      T.presentation.system.step a (T.decode ⟨x,hx⟩) = some (T.decode ⟨y,hi⟩) := by
    simpa only [LocalStepAgreement, hy] using agreement
  exact result.elim (fun hi _ => hi)

/-- Construct the exact map from the raw obligations; global readback is not a
field in RawRealization and is proved by the generic lifting theorem. -/
def raw_hom (T : Task σ C Input Output) (h : RawRealization T) :
    Hom (restrict T.runtime T.invariant (raw_closed T h)) T.presentation.system where
  map := T.decode
  step := by
    intro a c
    have agreement := h.2.2.2.1 a c
    change Option.map T.decode
      (match hs : T.runtime.step a c.val with
       | none => none
       | some y => some ⟨y, raw_closed T h a c.val c.property y hs⟩) =
      T.presentation.system.step a (T.decode c)
    split
    · rename_i hs
      have target : T.presentation.system.step a (T.decode c) = none := by
        simpa only [LocalStepAgreement, hs] using agreement
      simpa using target.symm
    · rename_i y hs
      have target : ∃ hi : T.invariant y,
          T.presentation.system.step a (T.decode c) = some (T.decode ⟨y,hi⟩) := by
        simpa only [LocalStepAgreement, hs] using agreement
      obtain ⟨hi, he⟩ := target
      simpa using he.symm
  read := h.2.2.2.2

theorem raw_cover (T : Task σ C Input Output) (h : RawRealization T) :
    ∀ x : Fin T.presentation.states, ∃ c, (raw_hom T h).map c = x := by
  intro x
  obtain ⟨c, _, hc⟩ := h.2.2.1 x
  exact ⟨c,hc⟩

theorem encoder_inverse (T : Task σ C Input Output) (h : RawRealization T)
    (x : Fin T.presentation.states) (c : {c : C // T.invariant c})
    (hc : T.encode x = some c) : T.decode c = x := by
  obtain ⟨c', he, hd⟩ := h.2.2.1 x
  have hsome : some c = some c' := hc.symm.trans he
  have eq : c = c' := Option.some.inj hsome
  simpa only [eq] using hd

/-- The actual supplied initial states, not a merely reachable alternative. -/
theorem raw_pointed (T : Task σ C Input Output) (h : RawRealization T) :
    ∃ (x : Fin T.presentation.states) (c : {c : C // T.invariant c}),
      T.initialSpec = some x ∧ T.initialRuntime = some c.val ∧
      ∀ p, Sat T.runtime c.val p ↔ Sat T.presentation.system x p := by
  obtain ⟨x,c,hx,hc,hi⟩ := h.1
  refine ⟨x,c,hx,hi,?_⟩
  intro p
  have hd := encoder_inverse T h x c hc
  have hp := invariant_sat T.runtime T.presentation.system T.invariant
    (raw_closed T h) (raw_hom T h) c p
  simpa only [raw_hom, hd] using hp

theorem raw_allState (T : Task σ C Input Output) (h : RawRealization T)
    (p : Formula σ) : ScopedLaw T.runtime T.invariant p ↔ AllStateLaw T.presentation.system p :=
  invariant_allState T.runtime T.presentation.system T.invariant (raw_closed T h)
    (raw_hom T h) (raw_cover T h) p

/-- Nonvacuous valid claims pull back to the SAME realized invariant scope.
This does not prove genesis, target application, or the origin of the validity. -/
theorem raw_validity_transport (T : Task σ C Input Output)
    (hr : RawRealization T) (hv : RawValidity T) :
    (∃ c : {c : C // T.invariant c}, T.lawScope (T.decode c)) ∧
    (∀ c : {c : C // T.invariant c}, T.lawScope (T.decode c) →
      ∀ p, T.claims p → Sat T.runtime c.val p) := by
  constructor
  · obtain ⟨x,hx⟩ := hv.1
    obtain ⟨c,_,hc⟩ := hr.2.2.1 x
    exact ⟨c, by simpa only [hc] using hx⟩
  · intro c hc p hp
    have hs := hv.2 (T.decode c) hc p hp
    exact (invariant_sat T.runtime T.presentation.system T.invariant
      (raw_closed T hr) (raw_hom T hr) c p).mpr hs

end B2.RealizationReadback
