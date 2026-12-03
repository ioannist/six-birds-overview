import SurrogatePackaging.H0Recovery
import SurrogatePackaging.ChainComplex
import SurrogatePackaging.TransitiveRecovery

namespace SurrogatePackaging
noncomputable section
open CategoryTheory

/-- Free F2 linearization of the *actual component quotient*, on arbitrary maps. -/
def componentLinearizationFunctor : FiniteTolerance ⥤ F2Space where
  obj T := ⟨FreeF2 (Component T.tolerance)⟩
  map f := H0.freeComponentMap f
  map_id T := by
    change Finsupp.lmapDomain F2 F2
        (Paper3.componentMap (ToleranceMap.id T.tolerance)) = LinearMap.id
    rw [Paper3.componentMap_id, Finsupp.lmapDomain_id]
  map_comp {X Y Z} f g := by
    change Finsupp.lmapDomain F2 F2
        (Paper3.componentMap (ToleranceMap.comp f g)) =
      (Finsupp.lmapDomain F2 F2 (Paper3.componentMap g)).comp
        (Finsupp.lmapDomain F2 F2 (Paper3.componentMap f))
    rw [Paper3.componentMap_comp, Finsupp.lmapDomain_comp]

/-- The natural H0 isomorphism has actual linear components and both inverse laws. -/
def h0NaturalIso : toleranceHomologyFunctor 0 ≅ componentLinearizationFunctor :=
  NatIso.ofComponents (fun T =>
    { hom := H0.toComponents T.tolerance
      inv := H0.fromComponents T.tolerance
      hom_inv_id := H0.from_to T.tolerance
      inv_hom_id := H0.to_from T.tolerance }) (by
        intro T S f
        exact H0.naturality f)

/-- A fixed-vertex relation inclusion induces maps in every homological degree.
This is an inclusion-induced map, NOT a persistence/barcode theorem. -/
def inclusionHomologyMap {X : Type} {T S : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y) (j : ℕ) :
    Homology (clique T) j →ₗ[F2] Homology (clique S) j :=
  homologyMap (cliqueInclusion h) j

theorem inclusionHomologyMap_comp {X : Type} {T S U : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y)
    (k : ∀ x y, S.r x y → U.r x y) (j : ℕ) :
    inclusionHomologyMap (fun x y ht => k x y (h x y ht)) j =
      (inclusionHomologyMap k j).comp (inclusionHomologyMap h j) := by
  have he : cliqueInclusion (fun x y ht => k x y (h x y ht)) =
      Complex.Map.comp (cliqueInclusion h) (cliqueInclusion k) := by ext x; rfl
  unfold inclusionHomologyMap
  rw [he]
  exact homologyMap_comp _ _ j

end
end SurrogatePackaging
