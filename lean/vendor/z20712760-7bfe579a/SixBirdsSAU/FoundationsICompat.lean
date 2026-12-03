import ClosureLadder

/-!
Foundations I import surface for SAU.

The vendored Foundations I Lean track is adapted locally to Lean v4.28.0 and is
now a direct Lake dependency. This module remains as a stable SAU-facing import
location and provides only aliases/re-exports over canonical `ClosureLadder`
declarations.
-/

namespace SixBirdsSAU

abbrev F1ClosureOp := ClosureOp
abbrev F1ClosureLadder := ClosureLadder
abbrev F1IdempotentEndo := ClosureLadder.IdempotentEndo

def F1PackagingPack {α β} (f : α → β) :=
  ClosureLadder.MetaPackaging.pack f

end SixBirdsSAU
