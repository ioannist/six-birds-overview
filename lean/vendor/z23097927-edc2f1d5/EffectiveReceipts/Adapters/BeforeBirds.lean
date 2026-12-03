import EffectiveReceipts.Continuity
import BeforeBirds.Freeness

/-! Import the exact four Paper2 modules. This adapter fills actual upstream
fields with theorems already derived locally. It never assumes
BeforeBirds.ClosurePresentationComplete to obtain the finitary closure. -/
namespace EffectiveReceipts
universe u
variable {α : Type u}

def beforeBirdsClosure (G : RuleSystem α) : BeforeBirds.PredicateClosure α where
  apply := closure G
  extensive := fun B r hr => closure_extensive G B hr
  monotone := fun h r hr => closure_mono G h hr
  idempotent := fun B r => by rw [closure_idempotent]

/-- Only the genuine singleton-premise fragment is recorded as a unary step.
Arbitrary conjunctive rules are retained by the constructed closure field. -/
def beforeBirdsPackage [DecidableEq α] (G : RuleSystem α) (B : Set α)
    (packageId : Nat) (name : String) : BeforeBirds.TheoryPackage α where
  packageId := packageId
  name := name
  seed := B
  closure := beforeBirdsClosure G
  internalStep := fun x y => G {x} y

theorem beforeBirds_free_iff_derivable [DecidableEq α] (G : RuleSystem α)
    (B : Set α) (packageId : Nat) (name : String) (r : α) :
    BeforeBirds.Free (beforeBirdsPackage G B packageId name) r ↔ Derivable G B r :=
  mem_closure_iff_derivable G B r

theorem beforeBirds_internalStep_sound [DecidableEq α] (G : RuleSystem α)
    (B : Set α) (packageId : Nat) (name : String) :
    BeforeBirds.InternalStepSound (beforeBirdsPackage G B packageId name) := by
  intro x y hx hxy
  apply closure_ruleClosed G B {x} y hxy
  intro z hz
  have hzx : z = x := Finset.mem_singleton.mp hz
  simpa only [hzx] using hx

/-- In the unary fragment, genuine completeness is derived rather than assumed.
For conjunction/nullary rules this extra hypothesis is unavailable. -/
theorem beforeBirds_unary_presentation_complete [DecidableEq α]
    (G : RuleSystem α) (B : Set α) (packageId : Nat) (name : String)
    (hunary : ∀ F r, G F r → ∃ x, F = {x}) :
    BeforeBirds.ClosurePresentationComplete (beforeBirdsPackage G B packageId name) := by
  refine ⟨beforeBirds_internalStep_sound G B packageId name, ?_⟩
  intro r hr
  obtain ⟨d⟩ := (beforeBirds_free_iff_derivable G B packageId name r).mp hr
  clear hr
  induction d with
  | seed r given => exact BeforeBirds.InternalDerivable.seed given
  | rule F r hg children ih =>
      obtain ⟨x, hx⟩ := hunary F r hg
      have hmem : x ∈ F := by rw [hx]; exact Finset.mem_singleton_self x
      exact BeforeBirds.InternalDerivable.step (ih ⟨x, hmem⟩) (hx ▸ hg)

end EffectiveReceipts
