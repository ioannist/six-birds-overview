import SurrogatePackaging.MatrixMaps

namespace SurrogatePackaging.MatrixSupport
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Implemented linear diagram on the fixed finite vertex carrier. -/
structure MatrixScaleDiagram where
  obj : Scale → Submodule ℂ (Mat X)
  map : ∀ {e t : Scale}, e.val ≤ t.val → obj e →ₗ[ℂ] obj t
  map_id : ∀ e, map (e := e) le_rfl = LinearMap.id
  map_comp : ∀ {a b c : Scale} (h : a.val ≤ b.val) (k : b.val ≤ c.val),
    (map k).comp (map h) = map (le_trans h k)

def fromToleranceDiagram (D : ToleranceScaleDiagram X) : MatrixScaleDiagram (X := X) where
  obj e := support (D.obj e).r
  map h := supportedMap (D.map h)
  map_id e := calc
    supportedMap (D.map (e := e) le_rfl) =
        supportedMap (ToleranceMap.id (D.obj e)) :=
      congrArg supportedMap (D.map_id e)
    _ = LinearMap.id := supportedMap_id (D.obj e)
  map_comp h k := by
    calc
      (supportedMap (D.map k)).comp (supportedMap (D.map h)) =
          supportedMap (ToleranceMap.comp (D.map h) (D.map k)) :=
        supportedMap_comp (D.map h) (D.map k)
      _ = supportedMap (D.map (le_trans h k)) :=
        congrArg supportedMap (D.map_comp h k)

def matrixScaleDiagram (d : Dissimilarity X) : MatrixScaleDiagram (X := X) :=
  fromToleranceDiagram (thresholdDiagram d)

/-- Fixed-carrier relation inclusion is literally inclusion of supported matrices. -/
theorem supported_inclusion_is_identity {T S : Tolerance X}
    (h : ∀ x y, T.r x y → S.r x y) (A : support T.r) :
    (supportedMap (ToleranceMap.inclusion h) A).val = A.val :=
  push_id A.val

end
end SurrogatePackaging.MatrixSupport
