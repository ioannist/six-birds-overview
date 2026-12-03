import C1.Bridge.Channels

/-! Finite-support rational experiments, including full clocked trace records.
P4's kernels require finite codomains. An unbounded clock/journal is not a finite
type; a finite list law avoids pretending otherwise. This is an adapter, not a
new general probability foundation. Coincident results retain additive mass. -/
namespace C1.FiniteLaw
open scoped BigOperators

abbrev Atoms (α : Type) := List (α × Rat)

def expectAtoms (xs : Atoms α) (f : α → Rat) : Rat :=
  (xs.map (fun a=>a.2*f a.1)).sum

structure Law (α : Type) where
  atoms : Atoms α
  nonnegative : ∀ a w, (a,w)∈atoms → 0≤w
  normalized : expectAtoms atoms (fun _=>1)=1

@[simp] theorem expect_nil (f : α → Rat) : expectAtoms [] f=0 := rfl
@[simp] theorem expect_cons (a : α) (w : Rat) (xs : Atoms α) (f : α → Rat) :
    expectAtoms ((a,w)::xs) f=w*f a+expectAtoms xs f := rfl

 theorem expect_append (xs ys : Atoms α) (f : α → Rat) :
    expectAtoms (xs++ys) f=expectAtoms xs f+expectAtoms ys f := by
  simp [expectAtoms,List.map_append,List.sum_append]

def weighted (w : Rat) (xs : Atoms α) : Atoms α := xs.map (fun p=>(p.1,w*p.2))

@[simp] theorem weighted_nil (w : Rat) : weighted w ([] : Atoms α) = [] := rfl

@[simp] theorem weighted_cons (w v : Rat) (a : α) (xs : Atoms α) :
    weighted w ((a,v) :: xs) = (a,w*v) :: weighted w xs := rfl

 theorem expect_weighted (w : Rat) (xs : Atoms α) (f : α → Rat) :
    expectAtoms (weighted w xs) f=w*expectAtoms xs f := by
  induction xs with
  | nil=>simp [weighted,expectAtoms]
  | cons p ps ih=>
    cases p
    simp only [weighted_cons,expect_cons,ih]
    ring

def bindAtoms (xs : Atoms α) (f : α → Atoms β) : Atoms β :=
  xs.flatMap (fun p=>weighted p.2 (f p.1))

@[simp] theorem bindAtoms_nil (f : α → Atoms β) : bindAtoms [] f = [] := rfl

@[simp] theorem bindAtoms_cons (a : α) (w : Rat) (xs : Atoms α) (f : α → Atoms β) :
    bindAtoms ((a,w) :: xs) f = weighted w (f a) ++ bindAtoms xs f := rfl

 theorem expect_bindAtoms (xs : Atoms α) (f : α → Atoms β) (g : β → Rat) :
    expectAtoms (bindAtoms xs f) g=expectAtoms xs (fun a=>expectAtoms (f a) g) := by
  induction xs with
  | nil=>rfl
  | cons p ps ih=>
    cases p
    simp only [bindAtoms_cons,expect_append,expect_weighted,expect_cons,ih]

 def pure (a : α) : Law α := ⟨[(a,1)],by intro b w h; simp at h; rcases h with ⟨rfl,rfl⟩; norm_num,
   by simp [expectAtoms]⟩

 def bind (μ : Law α) (K : α → Law β) : Law β where
  atoms:=bindAtoms μ.atoms (fun a=>(K a).atoms)
  nonnegative:=by
    intro b v h
    rcases List.mem_flatMap.mp h with ⟨⟨a,w⟩,ha,hb⟩
    rcases List.mem_map.mp hb with ⟨⟨z,u⟩,hz,he⟩
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact mul_nonneg (μ.nonnegative a w ha) ((K a).nonnegative z u hz)
  normalized:=by
    rw [expect_bindAtoms]
    simp only [Law.normalized]

 def expect (μ : Law α) (f : α → Rat) : Rat := expectAtoms μ.atoms f
 def map (μ : Law α) (f : α → β) : Law β := bind μ (fun a=>pure (f a))

theorem expect_bind (μ : Law α) (K : α → Law β) (f : β → Rat) :
    expect (bind μ K) f=expect μ (fun a=>expect (K a) f) := by
  simpa [expect, bind] using expect_bindAtoms μ.atoms (fun a => (K a).atoms) f

 @[simp] theorem expect_pure (a : α) (f : α → Rat) : expect (pure a) f=f a := by
  simp [expect,pure,expectAtoms]

 theorem expect_map (μ : Law α) (f : α → β) (g : β → Rat) :
    expect (map μ f) g=expect μ (fun a=>g (f a)) := by simp [map,expect_bind]

 theorem C1_T4_bind_assoc (μ : Law α) (K : α → Law β) (L : β → Law γ) (f : γ → Rat) :
    expect (bind (bind μ K) L) f=expect (bind μ (fun a=>bind (K a) L)) f := by
  simp only [expect_bind]

 theorem C1_T4_identity_left (a : α) (K : α → Law β) (f : β → Rat) :
    expect (bind (pure a) K) f=expect (K a) f := by simp [expect_bind]

 theorem C1_T4_identity_right (μ : Law α) (f : α → Rat) :
    expect (bind μ pure) f=expect μ f := by simp [expect_bind]

 def Every (μ : Law α) (P : α → Prop) : Prop :=
  ∀ a w, (a,w)∈μ.atoms → 0<w → P a

 theorem pure_every (a : α) (P : α → Prop) (h : P a) : Every (pure a) P := by
  intro b w hb _
  simp [pure] at hb
  rcases hb with ⟨rfl,rfl⟩
  exact h

 theorem C1_T4_support_discharge (μ : Law α) (K : α → Law β)
    (A : α → Prop) (G : α → β → Prop)
    (sender : Every μ A) (receiver : ∀ a,A a → Every (K a) (G a)) :
    Every (bind μ K) (fun b=>∃ a,A a ∧ G a b) := by
  intro b v hv hp
  rcases List.mem_flatMap.mp hv with ⟨⟨a,w⟩,ha,hb⟩
  rcases List.mem_map.mp hb with ⟨⟨z,u⟩,hz,he⟩
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩
  have hw:=μ.nonnegative a w ha
  have hu:=(K a).nonnegative z u hz
  have hw':0<w:=by nlinarith
  have hu':0<u:=by nlinarith
  have hA:=sender a w ha hw'
  exact ⟨a,hA,receiver a hA z u hz hu'⟩

 theorem support_mono (μ : Law α) (P Q : α → Prop)
    (h : Every μ P) (hpq : ∀ a,P a → Q a) : Every μ Q := by
  intro a w ha hw
  exact hpq a (h a w ha hw)

/-- A finite initial JOINT law is supplied, not reconstructed from marginals. -/
 def evolve (step : I → α → Law α) : Law α → List I → Law α
  | μ,[]=>μ
  | μ,i::is=>evolve step (bind μ (step i)) is

 theorem C1_T4_law_word_append (step : I → α → Law α) (μ : Law α) (xs ys : List I) :
    evolve step μ (xs++ys)=evolve step (evolve step μ xs) ys := by
  induction xs generalizing μ with
  | nil=>rfl
  | cons i is ih=>simpa [evolve] using ih (bind μ (step i))

theorem C1_T4_finite_word_contract (step : I → α → Law α) (μ : Law α)
    (Inv : α → Prop) (initial : Every μ Inv)
    (hlocal : ∀ i a,Inv a → Every (step i a) Inv) (word : List I) :
    Every (evolve step μ word) Inv := by
  induction word generalizing μ with
  | nil=>exact initial
  | cons i is ih=>
    apply ih (bind μ (step i))
    have h:=C1_T4_support_discharge μ (step i) Inv (fun _ b=>Inv b) initial (hlocal i)
    exact support_mono _ _ _ h (fun _ ⟨_,_,hb⟩=>hb)

 def mass [DecidableEq α] (μ : Law α) (a : α) : Rat :=
   expect μ (fun b=>if b=a then 1 else 0)

 theorem mass_nonnegative [DecidableEq α] (μ : Law α) (a : α) : 0 ≤ mass μ a := by
  unfold mass expect expectAtoms
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨⟨b,w⟩,hw,rfl⟩
  by_cases h : b = a <;> simp [h, μ.nonnegative b w hw]

 theorem total_mass [Fintype α] [DecidableEq α] (μ : Law α) : (∑ a,mass μ a)=1 := by
  have h : ∀ xs : Atoms α,
      (∑ a,expectAtoms xs (fun b=>if b=a then 1 else 0))=expectAtoms xs (fun _=>1) := by
    intro xs
    induction xs with
    | nil=>simp
    | cons p ps ih=>
      rcases p with ⟨b,w⟩
      simp [expect_cons,Finset.sum_add_distrib,← Finset.mul_sum,ih]
  exact (h μ.atoms).trans μ.normalized

/-- Exact finite-codomain adapter into the unchanged P4 kernel algebra. -/
 def kernel {A B : Type} [Fintype B] [DecidableEq B] (K : A → Law B) :
     LadderCompose.StochasticKernel A B where
   val:=fun a b=>mass (K a) b
   nonnegative:=fun a b=>mass_nonnegative (K a) b
   row_mass_one:=fun a=>total_mass (K a)

 theorem C1_T4_law_normalized (μ : Law α) : expect μ (fun _=>1)=1 := μ.normalized

/-- Pointwise equality of two actual interpretations transports every finite
query/observation probability, not just a selected successful value. -/
theorem C1_T4_execution_pushforward (μ : Law α) (actual reference : α → β)
    (hlocal : ∀ a,actual a=reference a) (f : β → Rat) :
    expect (map μ actual) f=expect (map μ reference) f := by
  have h:actual=reference:=funext hlocal
  rw [h]

end C1.FiniteLaw
