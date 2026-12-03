import B2.Language

/-! B2-T5, generic layer. Local exact homomorphisms preserve AND REFLECT
Option-valued words and this independently defined observation language.
An invariant is restricted only with an actual closure proof. The finite
stored-data instance is constructed in Reciprocity, not assumed here.
P1 term transport and P13 finite-word transport are cited precedents;
see references/PHASE_03_CITATIONS.md. -/
namespace B2.Adequacy
variable {σ : Signature} {X Y Z : Type}

/-- Exact for the whole partial result, including definedness. -/
structure Hom (A : System σ X) (B : System σ Y) where
  map : X → Y
  step : ∀ a x, (A.step a x).map map = B.step a (map x)
  read : ∀ i x, A.read i x = B.read i (map x)

def Hom.identity (A : System σ X) : Hom A A where
  map := id
  step := by intro a x; simp
  read := by intros; rfl

def Hom.comp {A : System σ X} {B : System σ Y} {C : System σ Z}
    (f : Hom A B) (g : Hom B C) : Hom A C where
  map := fun x => g.map (f.map x)
  step := by
    intro a x
    have h := (congrArg (fun u : Option Y => u.map g.map) (f.step a x)).trans
      (g.step a (f.map x))
    cases hs : A.step a x <;> simpa [hs] using h
  read := fun i x => (f.read i x).trans (g.read i (f.map x))

/-- No injectivity or surjectivity is needed for pointed exact readback. -/
theorem Hom.word {A : System σ X} {B : System σ Y} (f : Hom A B)
    (w : List σ.Command) (x : X) : (run A w x).map f.map = run B w (f.map x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases hx : A.step a x with
    | none =>
      have hy : B.step a (f.map x) = none := by simpa [hx] using (f.step a x).symm
      simp [run, hx, hy]
    | some y =>
      have hy : B.step a (f.map x) = some (f.map y) := by
        simpa [hx] using (f.step a x).symm
      simpa [run, hx, hy] using ih y

theorem Hom.defined {A : System σ X} {B : System σ Y} (f : Hom A B)
    (w : List σ.Command) (x : X) :
    (∃ y, run A w x = some y) ↔ ∃ z, run B w (f.map x) = some z := by
  have hw := f.word w x
  cases hx : run A w x with
  | none =>
    have hy : run B w (f.map x) = none := by simpa [hx] using hw.symm
    simp [hx, hy]
  | some y =>
    have hy : run B w (f.map x) = some (f.map y) := by simpa [hx] using hw.symm
    simp [hx, hy]

/-- Induction over the declared language, not over arbitrary state properties.
Negation is allowed because the atomic comparisons are equivalences. -/
theorem Hom.sat {A : System σ X} {B : System σ Y} (f : Hom A B)
    (x : X) (p : Formula σ) : Sat A x p ↔ Sat B (f.map x) p := by
  induction p with
  | truth => rfl
  | defined w => exact f.defined w x
  | readEq w i v =>
    have hw := f.word w x
    cases hx : run A w x with
    | none =>
      have hy : run B w (f.map x) = none := by simpa [hx] using hw.symm
      simp [Sat, hx, hy]
    | some y =>
      have hy : run B w (f.map x) = some (f.map y) := by simpa [hx] using hw.symm
      simp [Sat, hx, hy, f.read]
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq

theorem Hom.eval {A : System σ X} {B : System σ Y} (f : Hom A B)
    (x : X) (p : Formula σ) : B2.eval A x p = B2.eval B (f.map x) p := by
  have h : B2.eval A x p = true ↔ B2.eval B (f.map x) p = true :=
    (B2.eval_correct A x p).trans
      ((f.sat x p).trans (B2.eval_correct B (f.map x) p).symm)
  cases ha : B2.eval A x p <;> cases hb : B2.eval B (f.map x) p <;> simp_all

/-- Laws quantified only over the explicitly supplied state scope. -/
def ScopedLaw (A : System σ X) (K : X → Prop) (p : Formula σ) : Prop :=
  ∀ x, K x → Sat A x p

theorem Hom.scoped_laws {A : System σ X} {B : System σ Y} (f : Hom A B)
    (K : X → Prop) (H : Y → Prop)
    (sound : ∀ x, K x → H (f.map x))
    (cover : ∀ y, H y → ∃ x, K x ∧ f.map x = y) (p : Formula σ) :
    ScopedLaw A K p ↔ ScopedLaw B H p := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, he⟩ := cover y hy
    have hs := (f.sat x p).mp (h x hx)
    simpa [he] using hs
  · intro h x hx
    exact (f.sat x p).mpr (h (f.map x) (sound x hx))

theorem Hom.allState {A : System σ X} {B : System σ Y} (f : Hom A B)
    (cover : ∀ y, ∃ x, f.map x = y) (p : Formula σ) :
    AllStateLaw A p ↔ AllStateLaw B p := by
  constructor
  · intro h y
    obtain ⟨x, he⟩ := cover y
    have hs := (f.sat x p).mp (h x)
    simpa [he] using hs
  · intro h x
    exact (f.sat x p).mpr (h (f.map x))

/-- Every successful primitive successor remains in I. -/
def Closed (R : System σ X) (I : X → Prop) : Prop :=
  ∀ a x, I x → ∀ y, R.step a x = some y → I y

def restrict (R : System σ X) (I : X → Prop) (closed : Closed R I) :
    System σ {x : X // I x} where
  step := fun a x => match hs : R.step a x.val with
    | none => none
    | some y => some ⟨y, closed a x.val x.property y hs⟩
  read := fun i x => R.read i x.val

def inclusion (R : System σ X) (I : X → Prop) (closed : Closed R I) :
    Hom (restrict R I closed) R where
  map := Subtype.val
  step := by
    intro a x
    change Option.map Subtype.val
      (match hs : R.step a x.val with
       | none => none
       | some y => some ⟨y, closed a x.val x.property y hs⟩) = R.step a x.val
    split <;> simp_all
  read := by intros; rfl

theorem closed_word (R : System σ X) (I : X → Prop) (closed : Closed R I)
    (w : List σ.Command) (x : X) (hx : I x) (y : X)
    (hy : run R w x = some y) : I y := by
  induction w generalizing x with
  | nil =>
    have he : x = y := by simpa [run] using hy
    simpa [he] using hx
  | cons a w ih =>
    cases hs : R.step a x with
    | none => simp [run, hs] at hy
    | some z => exact ih z (closed a x hx z hs) (by simpa [run, hs] using hy)

/-- Ambient runtime readback on the invariant. The decoder is defined only on
I, so no arbitrary default decoded state or inhabitant outside I is required. -/
theorem invariant_sat (R : System σ X) (S : System σ Y)
    (I : X → Prop) (closed : Closed R I)
    (f : Hom (restrict R I closed) S) (x : {x : X // I x}) (p : Formula σ) :
    Sat R x.val p ↔ Sat S (f.map x) p :=
  ((inclusion R I closed).sat x p).symm.trans (f.sat x p)

theorem invariant_allState (R : System σ X) (S : System σ Y)
    (I : X → Prop) (closed : Closed R I)
    (f : Hom (restrict R I closed) S)
    (cover : ∀ y, ∃ x, f.map x = y) (p : Formula σ) :
    ScopedLaw R I p ↔ AllStateLaw S p := by
  constructor
  · intro h y
    obtain ⟨x, he⟩ := cover y
    have hs := (invariant_sat R S I closed f x p).mp (h x.val x.property)
    simpa [he] using hs
  · intro h x hx
    exact (invariant_sat R S I closed f ⟨x,hx⟩ p).mpr (h (f.map ⟨x,hx⟩))

/-- Useful for the autonomous-only mutation control: agreement on a subalphabet
proves arbitrary words there, but says nothing about omitted interventions. -/
theorem run_eq_on (A B : System σ X) (K : σ.Command → Prop)
    (stepAgreement : ∀ a, K a → ∀ x, A.step a x = B.step a x)
    (w : List σ.Command) (hw : ∀ a, a ∈ w → K a) (x : X) :
    run A w x = run B w x := by
  revert hw
  induction w generalizing x with
  | nil => intro _; rfl
  | cons a w ih =>
    intro hw
    have ha := stepAgreement a (hw a (by simp)) x
    have ht : ∀ b, b ∈ w → K b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    cases hs : B.step a x with
    | none => simp [run, ha, hs]
    | some y => simpa [run, ha, hs] using ih y ht

end B2.Adequacy
