import SixBirdsSAU.Framework.NativePromotionBridge
import Mathlib.SetTheory.Cardinal.Finite

/-!
Size minimality compares the actual promoted carriers in an explicitly declared
family over the same complete lower profile, scope and erased descriptor. Every
competitor must pass its own submitted evidence, instrument and native audits.
A family is a declaration of the comparison class, not a classification of all
source realizations. Natural-number size is restricted to finite carriers.
-/
namespace SixBirdsSAU.Framework.CardinalMinimality
open NativePromotionBridge

structure Family (F : NativeLowerProfile.Profile)
    (Γ₀ : NativeLowerProfile.Scope F) (E : SignatureSyntax.ErasedProfile) where
  Index : Type u
  package : Index → Package F Γ₀ E
  raw : (i : Index) → Raw (package i)
  declaration : (i : Index) → Declaration (package i)

namespace Family

variable {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
  {E : SignatureSyntax.ErasedProfile} (D : Family F Γ₀ E)

def Carrier (i : D.Index) := (D.package i).native.transition.promoted.Carrier

def Admitted (i : D.Index) : Prop := (D.raw i).Validated (D.declaration i)

variable {S : Type v} [Preorder S]

/-- The candidate belongs to the declared domain and is actually validated. -/
def On (sizeOf : Type _ → S) (domain : Set D.Index) (i : D.Index) : Prop :=
  i ∈ domain ∧ D.Admitted i ∧
    ∀ j, j ∈ domain → D.Admitted j → sizeOf (D.Carrier i) ≤ sizeOf (D.Carrier j)

def Minimum (sizeOf : Type _ → S) (i : D.Index) : Prop :=
  D.On sizeOf Set.univ i

def CardinalMinimum (i : D.Index) : Prop := D.Minimum Cardinal.mk i

def finiteDomain : Set D.Index := {i | Finite (D.Carrier i)}

def FiniteMinimum (i : D.Index) : Prop := D.On Nat.card D.finiteDomain i

/-- Coverage supplies size-dominating representatives for every admitted model.
It is required when transferring a minimum out of a restricted comparison class. -/
def ComparisonCoverage (sizeOf : Type _ → S) (domain : Set D.Index) : Prop :=
  ∀ j, D.Admitted j → ∃ k, k ∈ domain ∧ D.Admitted k ∧
    sizeOf (D.Carrier k) ≤ sizeOf (D.Carrier j)

theorem minimum_iff (sizeOf : Type _ → S) (i : D.Index) :
    D.Minimum sizeOf i ↔ D.Admitted i ∧
      ∀ j, D.Admitted j → sizeOf (D.Carrier i) ≤ sizeOf (D.Carrier j) := by
  simp [Minimum, On]

theorem restrict (sizeOf : Type _ → S) {domain smaller : Set D.Index}
    (subset : smaller ⊆ domain) {i : D.Index} (member : i ∈ smaller)
    (minimal : D.On sizeOf domain i) : D.On sizeOf smaller i :=
  ⟨member, minimal.2.1, fun j hj => minimal.2.2 j (subset hj)⟩

theorem global_of_coverage (sizeOf : Type _ → S) {domain : Set D.Index}
    {i : D.Index} (minimal : D.On sizeOf domain i)
    (coverage : D.ComparisonCoverage sizeOf domain) : D.Minimum sizeOf i := by
  apply (D.minimum_iff sizeOf i).mpr
  refine ⟨minimal.2.1, ?_⟩
  intro j checked
  obtain ⟨k, member, admitted, smaller⟩ := coverage j checked
  exact (minimal.2.2 k member admitted).trans smaller

theorem rejected_blocks (sizeOf : Type _ → S) (domain : Set D.Index)
    (i : D.Index) (rejected : ¬ D.Admitted i) : ¬ D.On sizeOf domain i :=
  fun minimal => rejected minimal.2.1

theorem outside_blocks (sizeOf : Type _ → S) (domain : Set D.Index)
    (i : D.Index) (outside : i ∉ domain) : ¬ D.On sizeOf domain i :=
  fun minimal => outside minimal.1

/-- All members preserve the entire lower theory value, including completion and audits. -/
theorem same_lower_theory (i j : D.Index) :
    (D.package i).native.transition.lower = (D.package j).native.transition.lower :=
  (D.package i).lowerTheory.trans (D.package j).lowerTheory.symm

theorem admitted_lower_answer (i : D.Index) (checked : D.Admitted i) :
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer (D.raw i).answer) PaperClaimStatus.accepted :=
  validated_lower_answer _ _ checked

/-- Well-ordering gives existence for a nonempty admitted finite class.
This asserts no computable search, uniqueness or canonical realization. -/
theorem finite_minimum_exists
    (inhabited : ∃ i, Finite (D.Carrier i) ∧ D.Admitted i) :
    ∃ i, D.FiniteMinimum i := by
  classical
  have ex : ∃ n : ℕ, ∃ i, Finite (D.Carrier i) ∧ D.Admitted i ∧ Nat.card (D.Carrier i) = n := by
    obtain ⟨i, finite, admitted⟩ := inhabited
    exact ⟨Nat.card (D.Carrier i), i, finite, admitted, rfl⟩
  obtain ⟨i, finite, admitted, size⟩ := Nat.find_spec ex
  refine ⟨i, finite, admitted, ?_⟩
  intro j hj checked
  rw [size]
  exact Nat.find_min' ex ⟨j, hj, checked, rfl⟩

end Family
end SixBirdsSAU.Framework.CardinalMinimality
