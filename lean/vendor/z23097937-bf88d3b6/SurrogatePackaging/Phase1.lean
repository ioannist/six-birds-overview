import SurrogatePackaging.Phase1Controls

/-! Phase-1 public surface. Family closure refers to the linked constituent proofs.
No aggregate metadata proposition is used to derive the mathematical results. -/
namespace SurrogatePackaging

def completedTheoremIds : List String := ["SPT-T0", "SPT-T1"]

/-- The inherited exactification is transported by the actually implemented map. -/
theorem SPT_T1_path_transport_and_reached_map
    {X Y : Type} {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    (∀ (n : ℕ) (x y : X), Steps T.r n x y → Steps S.r n (f.toFun x) (f.toFun y)) ∧
    (∀ x : X, Paper3.componentMap f (Paper3.componentProjection T x) =
      Paper3.componentProjection S (f.toFun x)) :=
  ⟨fun _ _ _ h => Steps.map f.toFun (fun _ _ hp => f.preserves hp) h,
   fun _ => rfl⟩

end SurrogatePackaging
