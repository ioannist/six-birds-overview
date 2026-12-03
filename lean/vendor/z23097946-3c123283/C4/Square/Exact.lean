import C4.Package.Types
namespace C4.Square

structure Diagram (A0 A1 B0 B1 : Type) where
  h0 : A0 → B0
  h1 : A1 → B1
  uA : A0 → A1
  uB : B0 → B1

def ExactOn {A0 A1 B0 B1 O : Type} (d : Diagram A0 A1 B0 B1)
    (scope : A0 → Prop) (observe : B1 → O) : Prop :=
  ∀ x, scope x → observe (d.h1 (d.uA x)) = observe (d.uB (d.h0 x))

def DefectAt {A0 A1 B0 B1 O : Type} (d : Diagram A0 A1 B0 B1)
    (scope : A0 → Prop) (observe : B1 → O) (x : A0) : Prop :=
  scope x ∧ observe (d.h1 (d.uA x)) ≠ observe (d.uB (d.h0 x))

theorem C4_T1_restrict {A0 A1 B0 B1 O : Type} (d : Diagram A0 A1 B0 B1)
    (S T : A0 → Prop) (o : B1 → O) (h : ExactOn d S o) (sub : ∀ x,T x → S x) :
    ExactOn d T o := fun x hx => h x (sub x hx)

theorem C4_T1_witness_refutes {A0 A1 B0 B1 O : Type} {d : Diagram A0 A1 B0 B1}
    {S : A0 → Prop} {o : B1 → O} {x : A0} (h : DefectAt d S o x) : ¬ ExactOn d S o := by
  intro eq
  exact h.2 (eq x h.1)

theorem C4_T1_defect_complete {A0 A1 B0 B1 O : Type} (d : Diagram A0 A1 B0 B1)
    (S : A0 → Prop) (o : B1 → O) : ¬ ExactOn d S o ↔ ∃ x,DefectAt d S o x := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro x hx
    by_contra hne
    exact hn ⟨x, hx, hne⟩
  · rintro ⟨x, hx, hne⟩ h
    exact hne (h x hx)

theorem C4_T1_postobserve {A0 A1 B0 B1 O P : Type} (d : Diagram A0 A1 B0 B1)
    (S : A0 → Prop) (o : B1 → O) (p : O → P) (h : ExactOn d S o) :
    ExactOn d S (p ∘ o) := fun x hx => congrArg p (h x hx)

theorem C4_T1_faithful_observation {A0 A1 B0 B1 O P : Type} (d : Diagram A0 A1 B0 B1)
    (S : A0 → Prop) (o : B1 → O) (p : O → P) (inj : Function.Injective p) :
    ExactOn d S (p ∘ o) ↔ ExactOn d S o := by
  constructor
  · intro h x hx
    exact inj (h x hx)
  · exact C4_T1_postobserve d S o p

/-- Re-present the compared source without deleting any scoped input. -/
theorem C4_T1_source_equiv {X Y Z : Type} (e : X ≃ Y) (f g : X → Z) (S : X → Prop) :
    (∀ y,S (e.symm y) → f (e.symm y)=g (e.symm y)) ↔ (∀ x,S x → f x=g x) := by
  constructor
  · intro h x hx
    simpa using h (e x) (by simpa using hx)
  · intro h y hy
    exact h (e.symm y) hy

/-- Vertical pasting requires the later observation to descend through the
first observation on the compared middle values. It is not free postprocessing. -/
theorem C4_T1_observed_paste {A0 A1 A2 B0 B1 B2 O1 O2 : Type}
    (h0 : A0 → B0) (h1 : A1 → B1) (h2 : A2 → B2)
    (u0 : A0 → A1) (u1 : A1 → A2) (v0 : B0 → B1) (v1 : B1 → B2)
    (S0 : A0 → Prop) (S1 : A1 → Prop) (o1 : B1 → O1) (o2 : B2 → O2)
    (first : ∀ x,S0 x → o1 (h1 (u0 x))=o1 (v0 (h0 x)))
    (second : ∀ y,S1 y → o2 (h2 (u1 y))=o2 (v1 (h1 y)))
    (scope : ∀ x,S0 x → S1 (u0 x))
    (descends : ∀ b c,o1 b=o1 c → o2 (v1 b)=o2 (v1 c)) :
    ∀ x,S0 x → o2 (h2 (u1 (u0 x)))=o2 (v1 (v0 (h0 x))) := by
  intro x hx
  exact (second (u0 x) (scope x hx)).trans (descends _ _ (first x hx))

theorem C4_T1_exact_paste {A0 A1 A2 B0 B1 B2 : Type}
    (h0 : A0 → B0) (h1 : A1 → B1) (h2 : A2 → B2)
    (u0 : A0 → A1) (u1 : A1 → A2) (v0 : B0 → B1) (v1 : B1 → B2)
    (hfirst : ∀ x,h1 (u0 x)=v0 (h0 x)) (hsecond : ∀ y,h2 (u1 y)=v1 (h1 y)) :
    ∀ x,h2 (u1 (u0 x))=v1 (v0 (h0 x)) := by
  intro x
  rw [hsecond,hfirst]

/-- A total pure map embeds into the partial/result comparison without
identifying an absent call with a successful value. -/
def pcomp {A B C : Type} (g : B → Option C) (f : A → Option B) : A → Option C :=
  fun x => (f x).bind g

theorem C4_T1_partial_assoc {A B C D : Type} (f : A → Option B)
    (g : B → Option C) (h : C → Option D) : pcomp h (pcomp g f)=pcomp (pcomp h g) f := by
  funext x
  cases hx : f x <;> simp [pcomp,hx]

theorem C4_T1_partial_admission {A B O : Type} (f g : A → Option B) (o : B → O)
    (h : ∀ x,(f x).map o=(g x).map o) : ∀ x,(f x).isSome=(g x).isSome := by
  intro x
  have he:=h x
  cases hf : f x <;> cases hg : g x <;> simp_all


def represent {A0 A1 B0 B1 C0 C1 D0 D1 : Type} (d : Diagram A0 A1 B0 B1)
    (a0 : A0 ≃ C0) (a1 : A1 ≃ C1) (b0 : B0 ≃ D0) (b1 : B1 ≃ D1) : Diagram C0 C1 D0 D1 :=
  ⟨fun x=>b0 (d.h0 (a0.symm x)),fun x=>b1 (d.h1 (a1.symm x)),
   fun x=>a1 (d.uA (a0.symm x)),fun x=>b1 (d.uB (b0.symm x))⟩

theorem C4_T1_faithful_represent {A0 A1 B0 B1 C0 C1 D0 D1 O : Type}
    (d : Diagram A0 A1 B0 B1) (S : A0 → Prop) (o : B1 → O)
    (a0 : A0 ≃ C0) (a1 : A1 ≃ C1) (b0 : B0 ≃ D0) (b1 : B1 ≃ D1) :
    ExactOn (represent d a0 a1 b0 b1) (fun x=>S (a0.symm x)) (fun y=>o (b1.symm y)) ↔ ExactOn d S o := by
  constructor
  · intro h x hx
    have z:=h (a0 x) (by simpa using hx)
    simpa [represent] using z
  · intro h x hx
    simpa [represent] using h (a0.symm x) hx

 theorem C4_T1_coarse_paste_counterexample :
   (∀ x : Bool,(fun _ : Bool=>()) false=(fun _ : Bool=>()) true) ∧
   (∀ x : Bool,(id x)=id x) ∧ (id false≠id true) := by
   exact ⟨fun _=>rfl,fun _=>rfl,by decide⟩

end C4.Square
