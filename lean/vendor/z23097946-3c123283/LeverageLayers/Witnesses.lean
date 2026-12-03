import LeverageLayers.Witnesses.Finite
import LeverageLayers.Witnesses.Chessboard
import LeverageLayers.Witnesses.Cubic
import LeverageLayers.Witnesses.Infinite

namespace LeverageLayers
namespace Failures
/-- FS2's declared certificate accounting charges the constructor its target oracle. -/
def hiddenConstructorDependencies {Lab : Type} (target : Lab) : Dependencies Lab where
  construction := {target}
  applicability := ∅
  law := ∅
  returns := ∅

theorem fs2_not_oracleFree {Lab : Type} (target : Lab) (Forb : Set Lab) (h : target ∈ Forb) :
    ¬(hiddenConstructorDependencies target).OracleFree Forb :=
  fun hf => fs2 target Forb h hf.1
/-- AT-2 / FS2: the actual target-reading constructor is used by a sound certificate. -/
def hiddenConstructorCertificate {X : Type} (P : X → Prop) [DecidablePred P] :
    Certificate P P where
  A := X × Bool
  e := hiddenConstructor P
  H := fun a => a.2 = true ∧ a.2 = decide (P a.1)
  G := fun a => P a.1
  applicable := fun x hx => ⟨by simpa [hiddenConstructor] using hx, rfl⟩
  law := fun a ha => by
    have h : decide (P a.1) = true := ha.2.symm.trans ha.1
    exact of_decide_eq_true h
  returns := fun _ _ => id
theorem hiddenConstructorCertificate_sound {X : Type} (P : X → Prop) [DecidablePred P] :
    ∀ x, P x → P x := (hiddenConstructorCertificate P).conclusion

/-- A certificate is explicitly paired with its constructor's declared dependencies. -/
def hiddenConstructorAudited {X Lab : Type} (P : X → Prop) [DecidablePred P] (target : Lab) :
    Certificate P P × Dependencies Lab :=
  (hiddenConstructorCertificate P, hiddenConstructorDependencies target)

theorem hiddenConstructor_link {X Lab : Type} (P : X → Prop) [DecidablePred P]
    (target : Lab) : (hiddenConstructorAudited P target).1.e = hiddenConstructor P ∧
    (hiddenConstructorAudited P target).2 = hiddenConstructorDependencies target := ⟨rfl, rfl⟩

theorem at2 {X Lab : Type} (P : X → Prop) [DecidablePred P]
    (target : Lab) (Forb : Set Lab) (h : target ∈ Forb) :
    (∀ x, P x → P x) ∧ ¬(hiddenConstructorAudited P target).2.OracleFree Forb :=
  ⟨hiddenConstructorCertificate_sound P, fs2_not_oracleFree target Forb h⟩
end Failures

namespace Chessboard
inductive Label where
  | colouring
  | annihilation
  | dualIdentity
  | totalWeight
  | target
  | translation
  deriving DecidableEq, Fintype

def forbidden : Set Label := {Label.target, Label.translation}
def dependencies : Dependencies Label where
  construction := {Label.colouring}
  applicability := {Label.annihilation}
  law := {Label.dualIdentity}
  returns := {Label.totalWeight}

theorem dependencies_oracleFree : dependencies.OracleFree forbidden := by
  simp [Dependencies.OracleFree, ForbiddenFree, dependencies, forbidden]

/-- The declared bundle is precisely the general weight law, not the board's target. -/
def weightLaw : DeclaredLaw certificate.A certificate.H certificate.G Label where
  premise := ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b c : Fin m → ℚ),
    A.transpose.mulVec c = 0 → ∀ w, A.mulVec w = b → c ⬝ᵥ b = 0
  labels := {Label.dualIdentity}
  holds := fun _ _ A b c hc w hw => dual_vanishes_on_solution A b c hc w hw
  derive := fun h c hc w hw => h 62 108 incidence (fun _ => 1) c hc w hw

def leverageCertificate : LeverageCertificate translation (fun _ => True) Label forbidden where
  certificate := { certificate with law := weightLaw.proof }
  dependencies := dependencies
  oracleFree := dependencies_oracleFree
  declaredLaw := weightLaw
  lawDerived := rfl
  lawAccounted := Set.Subset.rfl
theorem weightLaw_oracleFree : ForbiddenFree forbidden weightLaw.labels :=
  leverageCertificate.premises_oracleFree
end Chessboard

namespace ForbiddenLaw
/-- Negative D10 control: the bundle is the very target conclusion. -/
def translation : Translation Unit where
  P := fun _ => True
  Y := Unit
  τ := id
  Q := fun _ => True
  faithful := fun _ => Iff.rfl

def law : DeclaredLaw Unit (fun _ => True) (fun _ => True) Unit where
  premise := ∀ x : Unit, True → translation.P x
  labels := {()}
  holds := fun _ _ => True.intro
  derive := fun h a ha => h a ha

def certificate : ClosureCertificate translation (fun _ => True) where
  A := Unit
  e := id
  H := fun _ => True
  G := fun _ => True
  applicable := fun _ _ => True.intro
  law := law.proof
  returns := fun _ _ => id

def dependencies : Dependencies Unit where
  construction := ∅
  applicability := ∅
  law := law.labels
  returns := ∅

theorem target_premise_rejected : certificate.law = law.proof ∧
    law.labels ⊆ dependencies.law ∧ ¬dependencies.OracleFree ({()} : Set Unit) := by
  refine ⟨rfl, Set.Subset.rfl, ?_⟩
  intro h
  exact Set.disjoint_left.mp h.2.2.1
    (show () ∈ dependencies.law by simp [dependencies, law]) (by simp)
end ForbiddenLaw

namespace CompositionWitness
abbrev domain (x : Fin 4) : Prop := x.val % 2 = 0
abbrev countTarget (x : Fin 4) : Prop := x = 0 ∨ x = 2

abbrev squaredEven (x : Fin 4) : Prop := 2 ∣ (x.val + 2)^2

/-- The first ambient is ℕ, with a nonidentity shift and the general divisibility law. -/
def parity : Certificate domain squaredEven where
  A := ℕ
  e := fun x => x.val + 2
  H := fun a => 2 ∣ a
  G := fun a => 2 ∣ a^2
  applicable := by decide
  law := fun a ha => by simpa [pow_two] using dvd_mul_of_dvd_left ha a
  returns := fun _ _ => id

/-- Comparing through the natural mod-4 readout makes nonidentity well typed. -/
theorem parity_nonidentity : (fun x : Fin 4 => (⟨(x.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) ≠ id := by
  intro h
  have h0 := congrFun h 0
  exact (by decide : (2 : Fin 4) ≠ 0) h0

theorem parity_constructor : parity.e = (fun x => x.val + 2) := rfl

def counting : Certificate domain countTarget := parity.sequential id squaredEven countTarget
  (fun _ _ => id) (by decide) (fun _ _ => id)

theorem two_stage : ∀ x, domain x → countTarget x := counting.conclusion
end CompositionWitness
end LeverageLayers
