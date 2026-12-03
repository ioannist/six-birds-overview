import ResourceAccessibility.Basic

namespace ResourceAccessibility.Verification

structure CertificateSystem (Instance Claim : Type) where
  Certificate : Type
  verifies : Instance → Claim → Certificate → Bool
  meaning : Instance → Claim → Prop

namespace CertificateSystem

def Sound (V : CertificateSystem Instance Claim) : Prop :=
  ∀ i c cert, V.verifies i c cert = true → V.meaning i c

def CompleteOn (V : CertificateSystem Instance Claim)
    (scope : Instance → Claim → Prop) : Prop :=
  ∀ i c, scope i c → V.meaning i c → ∃ cert, V.verifies i c cert = true

end CertificateSystem

inductive VerificationTarget where
  | pointOutput
  | wholeProgram
  | optimality
  | catalogCompleteness
  deriving Repr, DecidableEq, BEq

end ResourceAccessibility.Verification
