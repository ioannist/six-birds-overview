import SixBirdsSAU.Framework.Certificate

/-!
Operational profile templates for exact-update mechanisms. The parameter is
material data, not a certificate: interpreting a template determines the lower
problem, update, selected expression, returned answer, and all six obligations.
No proposition-valued conclusion slot is supplied by a caller.

This is a realization of the exact-update fragment of the source profile
grammar, not a classification of all mathematical SAU profiles.
-/

namespace SixBirdsSAU.Framework.TypedProfile

structure Skeleton where
  Material : Type u
  profile : Material → LowerProblemProfile.{0, 0, 0, 0, 0, 0}
  problem : (m : Material) → (profile m).Problem
  bridge : (m : Material) →
    UpdateContext.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} (profile m) (problem m)
  update : (m : Material) → (bridge m).State → (bridge m).State
  answer : (m : Material) → Ans0 (profile m) (problem m)

/-- All slot types are interpreted on the same material parameter. -/
def Skeleton.Saturation (S : Skeleton) (m : S.Material) : Prop :=
  ProfileSaturated (S.profile m) (S.problem m)

def Skeleton.Strictness (S : Skeleton) (m : S.Material) : Prop :=
  Strict (S.bridge m).shadow (S.bridge m).promotedView

def Skeleton.NonDescent (S : Skeleton) (m : S.Material) : Prop :=
  (S.bridge m).NonDesc (S.update m)

def Skeleton.Descent (S : Skeleton) (m : S.Material) : Prop :=
  (S.bridge m).AuditedReturn (S.update m) (S.answer m)

def Skeleton.Resolution (S : Skeleton) (m : S.Material) : Prop :=
  ProfileAcceptedAnswer (S.profile m) (S.problem m) (S.answer m)

def Skeleton.Audit (S : Skeleton) (m : S.Material) : Prop :=
  (S.bridge m).AuditPasses (S.update m) (S.answer m)

def Skeleton.Nonclaim (S : Skeleton) (m : S.Material) : Prop :=
  (S.profile m).lowerNonclaims (S.problem m) (S.answer m)

/-- Erasure removes the chosen material value, retaining its dependent recipe. -/
def erase (C : (S : Skeleton) × S.Material) : Skeleton := C.1

/-- Equality of retained templates gives their identity typed isomorphism. -/
def SameTemplate (C D : (S : Skeleton) × S.Material) : Prop :=
  erase C = erase D

structure ValidatedInstance (S : Skeleton) where
  material : S.Material
  certificate : ProofPackage (S.bridge material) (S.update material) (S.answer material)

def ValidatedInstance.raw {S : Skeleton} (C : ValidatedInstance S) :
    (T : Skeleton) × T.Material := ⟨S, C.material⟩

end SixBirdsSAU.Framework.TypedProfile
