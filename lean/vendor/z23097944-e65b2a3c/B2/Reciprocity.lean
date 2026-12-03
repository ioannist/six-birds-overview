import B2.RuntimeReadback
import B2.Logic.Polarity

/-! B2-T5's constructed instance. Every field of the comparison is fixed by the
same finite presentation, reached quotient, table, bytes, loader, environment
and initial state. No arbitrary engine is assumed adequate. The receipt and
P12 source-program adapters remain Phase 4. -/
namespace B2.Reciprocity
open Adequacy
variable {σ : Signature} {X : Type}

/-- Choose the success output of the actual finite checker; a failure contradicts
the independently proved gates. There is no choice of an unrelated quotient. -/
def checkedInduction (E : FiniteCarrier X) (S : System σ X) {k : Nat}
    (q : X → Fin k) (hg : Induction.Gates S q) : Induction.Descended S q :=
  match Induction.induce E S q with
  | .success D => D
  | .failure obstruction => False.elim (obstruction.refutes hg)

theorem checkedInduction_result (E : FiniteCarrier X) (S : System σ X) {k : Nat}
    (q : X → Fin k) (hg : Induction.Gates S q) :
    Induction.induce E S q = .success (checkedInduction E S q hg) := by
  cases he : Induction.induce E S q with
  | success D => simp [checkedInduction, he]
  | failure obstruction => exact False.elim (obstruction.refutes hg)

def inducedHom (S : System σ X) {k : Nat} (q : X → Fin k)
    (D : Induction.Descended S q) : Hom S D.system where
  map := Induction.lift q
  step := fun a x => (D.step_commutes a x).symm
  read := fun i x => (D.read_commutes i x).symm

theorem lift_surjective {k : Nat} (q : X → Fin k) :
    ∀ y : Induction.Image q, ∃ x, Induction.lift q x = y := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

def data (E : FiniteCarrier X) (S : System σ X) : Stored.Data σ :=
  ⟨E.size, Stored.tabulate (Coordinates.presentation E S).system⟩

def bytes (E : FiniteCarrier X) (S : System σ X) : List Nat := Stored.encode (data E S)

/-- The actual table-reading engine, specialized using the proved primitive
lookup equations from Phase 2. This is not a supplied global adequacy field. -/
def compiled (E : FiniteCarrier X) (S : System σ X) :
    Hom (Runtime.system .table (data E S).table) S where
  map := E.decode
  step := Runtime.compiled_coordinates_step E S
  read := Runtime.compiled_coordinates_read E S

/-- The semantic state range is Fin E.size; the untyped wrapper's corresponding
Nat invariant is proved closed by Runtime.rawStep_invariant. -/
theorem B2_T5_word (E : FiniteCarrier X) (S : System σ X)
    (w : List σ.Command) (c : Fin E.size) :
    (run (Runtime.system .table (data E S).table) w c).map E.decode = run S w (E.decode c) :=
  (compiled E S).word w c

theorem B2_T5_language (E : FiniteCarrier X) (S : System σ X)
    (c : Fin E.size) (p : Formula σ) :
    Sat (Runtime.system .table (data E S).table) c p ↔ Sat S (E.decode c) p :=
  (compiled E S).sat c p

theorem B2_T5_allState (E : FiniteCarrier X) (S : System σ X) (p : Formula σ) :
    AllStateLaw (Runtime.system .table (data E S).table) p ↔ AllStateLaw S p :=
  (compiled E S).allState (fun x => ⟨E.encode x, E.decode_encode x⟩) p

/-- Exact accepted object with all supplied environmental gates. -/
def activated (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes) : Activation.Activated σ where
  bytes := bytes E S
  data := data E S
  decoded := Stored.B2_T3_roundtrip _
  engine := .table
  policy := policy
  environment := env
  allowed := hg
  stored := hs
  initial := E.encode x0

/-- The real loader returns this exact object, not merely some object with
matching labels. Proof fields are irrelevant; code, table, engine and context
are fixed data. -/
theorem activated_loader (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes) :
    Activation.activate σ (bytes E S) .table policy env (some (E.encode x0).val) =
      .ok (activated E S x0 policy env hg hs) := by
  have hd : Stored.decode σ (bytes E S) = .ok (data E S) := Stored.B2_T3_roundtrip _
  have hp := (Runtime.checkRequirements_iff _ _).mpr hg
  have hi : (E.encode x0).val < (data E S).states := (E.encode x0).isLt
  have hz : (data E S).states ≠ 0 := by omega
  unfold Activation.activate
  split
  · rename_i reason hdecode
    rw [hdecode] at hd
    contradiction
  · rename_i d hdecode
    have hd' : d = data E S := Except.ok.inj (hdecode.symm.trans hd)
    subst d
    split
    · rename_i reason hrequirements
      rw [hrequirements] at hp
      contradiction
    · rename_i u hrequirements
      cases u
      split
      · omega
      · simp only [hz, ↓reduceIte]
        split
        · rfl
        · rename_i hinitial
          exact False.elim (hinitial hi)

def operational (a : Activation.Activated σ) : System σ (Fin a.data.states) :=
  Runtime.system a.engine a.data.table

def pointed (a : Activation.Activated σ) : Pointed σ :=
  ⟨Fin a.data.states, operational a, a.initial⟩

theorem activated_initial (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes) :
    E.decode (activated E S x0 policy env hg hs).initial = x0 := E.decode_encode x0

theorem B2_T5_pointed (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes) (p : Formula σ) :
    (pointed (activated E S x0 policy env hg hs)).satisfies p ↔ Sat S x0 p := by
  change Sat (Runtime.system .table (data E S).table) (E.encode x0) p ↔ Sat S x0 p
  simpa only [E.decode_encode] using B2_T5_language E S (E.encode x0) p

/-- Actual budgeted run readback. Outer refusal and inner semantic undefinedness
remain distinct. The bound is per submitted finite word. -/
theorem activated_run (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes)
    (w : List σ.Command) (b : Nat) (hb : w.length * (σ.commands + E.size) ≤ b) :
    ((activated E S x0 policy env hg hs).run w b).stop.result.map
        (fun result => result.map E.decode) = some (run S w x0) := by
  change (Runtime.execute .table (data E S).table policy env w (E.encode x0) b).stop.result.map
    (fun result => result.map E.decode) = some (run S w x0)
  rw [Runtime.B2_T5_budgeted .table (data E S).table policy env w (E.encode x0) b hg hb]
  simp only [Option.map_some]
  exact congrArg some (by simpa only [E.decode_encode] using B2_T5_word E S w (E.encode x0))

theorem activated_readWord (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (w : List σ.Command) (i : σ.Observation) (b : Nat)
    (hb : w.length * (σ.commands + E.size) + (σ.observations + E.size) ≤ b) :
    Runtime.readWord .table (data E S).table policy env w (E.encode x0) i b =
      .ok ((run S w x0).map (S.read i)) := by
  rw [Runtime.B2_T5_readWord .table (data E S).table policy env w (E.encode x0) i b hg hb]
  rw [Runtime.Hom_readWord (compiled E S) w (E.encode x0) i]
  simp only [compiled, E.decode_encode]

/-- Representation recovery, actual initialization, pointed readback and the
separately justified all-state result. This is the finite reify/activate core. -/
theorem B2_T5_reciprocity (E : FiniteCarrier X) (S : System σ X) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E S).length ≤ env.storageBytes) :
    Activation.activate σ (bytes E S) .table policy env (some (E.encode x0).val) =
        .ok (activated E S x0 policy env hg hs) ∧
    Stored.readPresentation σ (bytes E S) = .ok (Coordinates.presentation E S) ∧
    (∀ p, (pointed (activated E S x0 policy env hg hs)).satisfies p ↔ Sat S x0 p) ∧
    (∀ p, AllStateLaw (operational (activated E S x0 policy env hg hs)) p ↔ AllStateLaw S p) :=
  ⟨activated_loader E S x0 policy env hg hs,
   Stored.B2_T3_presentation (Coordinates.presentation E S),
   B2_T5_pointed E S x0 policy env hg hs,
   B2_T5_allState E S⟩

/-- Complete same-object pipeline, parameterized by the ACTUAL successful
Induce output. checkedInduction_result constructs that success witness whenever
the finite gates hold; no unexecuted existence assumption is necessary. Any
explicit bijective coordinates of the reached image may be used, including
the canonical imageCarrier or the declared nonidentity laboratory coordinates. -/
theorem B2_T5_pipeline (rawE : FiniteCarrier X) (raw : System σ X) {k : Nat}
    (q : X → Fin k) (D : Induction.Descended raw q)
    (hD : Induction.induce rawE raw q = .success D)
    (E : FiniteCarrier (Induction.Image q)) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E D.system).length ≤ env.storageBytes) :
    let a := activated E D.system (Induction.lift q x0) policy env hg hs
    Induction.induce rawE raw q = .success D ∧
    Activation.activate σ a.bytes .table policy env (some a.initial.val) = .ok a ∧
    Stored.readPresentation σ a.bytes = .ok (Coordinates.presentation E D.system) ∧
    (∀ w, (run (operational a) w a.initial).map E.decode =
      (run raw w x0).map (Induction.lift q)) ∧
    (∀ p, (pointed a).satisfies p ↔ Sat raw x0 p) ∧
    (∀ p, AllStateLaw (operational a) p ↔ AllStateLaw raw p) := by
  dsimp only
  refine ⟨hD, activated_loader E D.system (Induction.lift q x0) policy env hg hs,
    Stored.B2_T3_presentation (Coordinates.presentation E D.system), ?_, ?_, ?_⟩
  · intro w
    change (run (Runtime.system .table (data E D.system).table) w
      (E.encode (Induction.lift q x0))).map E.decode = (run raw w x0).map (Induction.lift q)
    rw [B2_T5_word, E.decode_encode]
    exact ((inducedHom raw q D).word w x0).symm
  · intro p
    exact (B2_T5_pointed E D.system (Induction.lift q x0) policy env hg hs p).trans
      ((inducedHom raw q D).sat x0 p).symm
  · intro p
    exact (B2_T5_allState E D.system p).trans
      ((inducedHom raw q D).allState (lift_surjective q) p).symm

/-- The entire raw-to-quotient pipeline for an ACTUAL budgeted execution. -/
theorem pipeline_run (raw : System σ X) {k : Nat} (q : X → Fin k)
    (D : Induction.Descended raw q) (E : FiniteCarrier (Induction.Image q)) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes E D.system).length ≤ env.storageBytes)
    (w : List σ.Command) (b : Nat) (hb : w.length * (σ.commands + E.size) ≤ b) :
    ((activated E D.system (Induction.lift q x0) policy env hg hs).run w b).stop.result.map
      (fun result => result.map E.decode) = some ((run raw w x0).map (Induction.lift q)) := by
  rw [activated_run E D.system (Induction.lift q x0) policy env hg hs w b hb]
  exact congrArg some ((inducedHom raw q D).word w x0).symm

/-- Fully constructive default: compute the quotient and canonical reached
coordinates, then load the same generated bytes. This returns actual initialized
data, not a certificate with an assumed adequacy proposition. -/
def canonicalPipeline (rawE : FiniteCarrier X) (raw : System σ X) {k : Nat}
    (q : X → Fin k) (gate : Induction.Gates raw q) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes (Coordinates.imageCarrier rawE q)
      (checkedInduction rawE raw q gate).system).length ≤ env.storageBytes) :
    Activation.Activated σ :=
  activated (Coordinates.imageCarrier rawE q) (checkedInduction rawE raw q gate).system
    (Induction.lift q x0) policy env hg hs

theorem canonicalPipeline_readback (rawE : FiniteCarrier X) (raw : System σ X) {k : Nat}
    (q : X → Fin k) (gate : Induction.Gates raw q) (x0 : X)
    (policy : Runtime.Policy σ) (env : Runtime.Environment)
    (hg : Runtime.Allowed policy.allRequirements env)
    (hs : (bytes (Coordinates.imageCarrier rawE q)
      (checkedInduction rawE raw q gate).system).length ≤ env.storageBytes)
    (p : Formula σ) :
    (pointed (canonicalPipeline rawE raw q gate x0 policy env hg hs)).satisfies p ↔ Sat raw x0 p := by
  exact (B2_T5_pointed (Coordinates.imageCarrier rawE q) (checkedInduction rawE raw q gate).system
    (Induction.lift q x0) policy env hg hs p).trans
    ((inducedHom raw q (checkedInduction rawE raw q gate)).sat x0 p).symm

/-- The readback recovers the selected pointed theory, not the theory of all
models of a possibly incomplete seed axiom set. -/
theorem selected_closure_bound {M : Type} (sat : M → Formula σ → Prop)
    (Γ : Formula σ → Prop) (m : M) (hm : Logic.Mod sat Γ m) :
    Logic.Included (Logic.StatementClosure sat Γ) (sat m) :=
  Logic.closure_true_in_selected_model sat Γ m hm

end B2.Reciprocity
