import BeforeBirds.Closure

/-! Finite theory packages and package-relative freeness. -/
namespace BeforeBirds

structure TheoryPackage (α : Type u) where
  packageId : PackageId
  name : String
  seed : α → Prop
  closure : PredicateClosure α
  internalStep : α → α → Prop

/-- Free means supplied by the fixed package closure, not operationally cheap. -/
def Free (T : TheoryPackage α) (x : α) : Prop :=
  T.closure T.seed x

theorem seed_free (T : TheoryPackage α) {x : α} (hx : T.seed x) : Free T x := by
  exact T.closure.extensive T.seed x hx

end BeforeBirds
