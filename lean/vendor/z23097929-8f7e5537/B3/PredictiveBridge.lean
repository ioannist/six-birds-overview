import B3.ResidualReplay

/-! B3-T4. Reached predictive factor: direction and scope adapted from P3's
QuotientAtlas.Predictive.Sufficiency (R-PREDICTIVE). This self-contained local
specialization keeps the small core independent of the P3 Mathlib world.
Representative choice is mathematical, not the finite collision algorithm. -/
namespace B3.Predictive
variable {H D T V : Type}

def Equivalent (observe : H → T → V) (x y : H) : Prop :=
  ∀ t, observe x t = observe y t

def testSetoid (observe : H → T → V) : Setoid H where
  r := Equivalent observe
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm,
    fun h k t => (h t).trans (k t)⟩

abbrev Classes (observe : H → T → V) := Quotient (testSetoid observe)
abbrev Reached (encode : H → D) := {d : D // ∃ x, encode x = d}

def FutureSufficient (observe : H → T → V) (encode : H → D) : Prop :=
  ∀ x y, encode x = encode y → Equivalent observe x y

noncomputable def factor (observe : H → T → V) (encode : H → D)
    (r : Reached encode) : Classes observe :=
  Quotient.mk _ (Classical.choose r.property)

theorem factor_on (observe : H → T → V) (encode : H → D)
    (hs : FutureSufficient observe encode) (x : H) :
    factor observe encode ⟨encode x,⟨x,rfl⟩⟩ = Quotient.mk _ x := by
  apply Quotient.sound
  exact hs _ x (Classical.choose_spec (show ∃ y, encode y = encode x from ⟨x,rfl⟩))

theorem factor_surjective (observe : H → T → V) (encode : H → D)
    (hs : FutureSufficient observe encode) :
    ∀ q : Classes observe, ∃ r : Reached encode, factor observe encode r = q := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨⟨encode x,⟨x,rfl⟩⟩,factor_on observe encode hs x⟩

theorem factor_unique (observe : H → T → V) (encode : H → D)
    (hs : FutureSufficient observe encode) (g : Reached encode → Classes observe)
    (hg : ∀ x, g ⟨encode x,⟨x,rfl⟩⟩ = Quotient.mk _ x) :
    g = factor observe encode := by
  funext r
  rcases r with ⟨d,x,hx⟩
  subst d
  exact (hg x).trans (factor_on observe encode hs x).symm

/-- Read observations separate all of Bool^n; proof uses the independently
constructed read/tabulate inverse, not any candidate's encoding. -/
theorem vector_ext (x y : Ports.Vec n)
    (h : ∀ i, Ports.read x i = Ports.read y i) : x = y := by
  have he : Ports.read x = Ports.read y := funext h
  calc
    x = Ports.tabulate n (Ports.read x) := (Ports.tabulate_read x).symm
    _ = Ports.tabulate n (Ports.read y) := congrArg (Ports.tabulate n) he
    _ = y := Ports.tabulate_read y

theorem read_equivalence (x y : Ports.Vec n) : Equivalent Ports.read x y ↔ x = y :=
  ⟨vector_ext x y, fun h => by subst y; exact fun _ => rfl⟩

theorem B3_T4_future_sufficient (c : Residual.ReadCandidate n C)
    (hp : Residual.OnePass c) (hf : Residual.ReadFaithful c) :
    FutureSufficient Ports.read c.endpoint := by
  intro x y he i
  exact Residual.B3_T4_read_kernel c hp hf x y he i

/-- Injectivity is a CONSEQUENCE for this read-complete family. It was not
included in OnePass, ReadFaithful, or the original ObservableFaithful. -/
theorem B3_T4_endpoint_injective (c : Residual.ReadCandidate n C)
    (hp : Residual.OnePass c) (hf : Residual.ReadFaithful c) :
    Function.Injective c.endpoint := by
  intro x y he
  exact vector_ext x y (B3_T4_future_sufficient c hp hf x y he)

theorem B3_T4_reached_predictive (c : Residual.ReadCandidate n C)
    (hp : Residual.OnePass c) (hf : Residual.ReadFaithful c) :
    ∀ q : Classes (@Ports.read n), ∃ r : Reached c.endpoint,
      factor Ports.read c.endpoint r = q :=
  factor_surjective _ _ (B3_T4_future_sufficient c hp hf)

end B3.Predictive
