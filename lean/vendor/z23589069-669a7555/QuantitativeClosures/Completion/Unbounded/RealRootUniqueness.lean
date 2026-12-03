import QuantitativeClosures.Completion.Unbounded.UnboundedRootUniqueness
import QuantitativeClosures.Completion.Unbounded.ComplexGraph
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem complex_graph_coordinates (A : H →ₗ.[ℝ] H) (v w : ComplexHilbert H) :
    (v,w) ∈ (complexGraph A).graph ↔
      (realPart v,realPart w) ∈ A.graph ∧ (imagPart v,imagPart w) ∈ A.graph := by
  constructor
  · intro h
    obtain ⟨x,hx,hw⟩ := (complexGraph A).mem_graph_iff.mp h
    change (x:ComplexHilbert H)=v at hx
    change complexGraph A x=w at hw
    have hr := congrArg (realPart (H:=H)) hw
    have hi := congrArg (imagPart (H:=H)) hw
    have hxr := congrArg (realPart (H:=H)) hx
    have hxi := congrArg (imagPart (H:=H)) hx
    exact ⟨A.mem_graph_iff.mpr ⟨⟨realPart x,x.property.1⟩,hxr,hr⟩,
      A.mem_graph_iff.mpr ⟨⟨imagPart x,x.property.2⟩,hxi,hi⟩⟩
  · rintro ⟨hr,hi⟩
    obtain ⟨x,hx,hy⟩ := A.mem_graph_iff.mp hr
    obtain ⟨u,hu,hw⟩ := A.mem_graph_iff.mp hi
    change (x:H)=realPart v at hx
    change (u:H)=imagPart v at hu
    have hv : v ∈ (complexGraph A).domain := ⟨hx ▸ x.property,hu ▸ u.property⟩
    refine (complexGraph A).mem_graph_iff.mpr ⟨⟨v,hv⟩,rfl,?_⟩
    apply complexHilbert_ext
    · change A ⟨realPart v,hv.1⟩=realPart w
      have he : (⟨realPart v,hv.1⟩ : A.domain)=x := Subtype.ext hx.symm
      rw [he]; exact hy
    · change A ⟨imagPart v,hv.2⟩=imagPart w
      have he : (⟨imagPart v,hv.2⟩ : A.domain)=u := Subtype.ext hu.symm
      rw [he]; exact hw

/-- The square requires BOTH coordinates at BOTH successive domain tests. -/
theorem complex_squared_graph_coordinates (A : H →ₗ.[ℝ] H) (v w : ComplexHilbert H) :
    (v,w) ∈ squaredGraph (complexGraph A) ↔
      (realPart v,realPart w) ∈ squaredGraph A ∧
        (imagPart v,imagPart w) ∈ squaredGraph A := by
  constructor
  · rintro ⟨hf,ha,hv⟩
    exact ⟨⟨hf.1,ha.1,congrArg realPart hv⟩,⟨hf.2,ha.2,congrArg imagPart hv⟩⟩
  · rintro ⟨⟨hr,har,hvr⟩,⟨hi,hai,hvi⟩⟩
    refine ⟨⟨hr,hi⟩,⟨har,hai⟩,?_⟩
    exact complexHilbert_ext hvr hvi

theorem complex_squared_graph_return (A L : H →ₗ.[ℝ] H)
    (hsq : squaredGraph A=(L.graph : Set (H × H))) :
    squaredGraph (complexGraph A)=((complexGraph L).graph : Set (ComplexHilbert H × ComplexHilbert H)) := by
  ext ⟨v,w⟩
  rw [complex_squared_graph_coordinates,hsq]
  exact (complex_graph_coordinates L v w).symm

theorem complexGraph_faithful (A C : H →ₗ.[ℝ] H) (he : complexGraph A=complexGraph C) : A=C := by
  have hg : A.graph=C.graph := by
    ext p
    have hh := complex_graph_coordinates A (realEmbed p.1) (realEmbed p.2)
    have hh' := complex_graph_coordinates C (realEmbed p.1) (realEmbed p.2)
    rw [he] at hh
    simpa [realEmbed] using hh.symm.trans hh'
  exact le_antisymm (LinearPMap.le_of_le_graph hg.le) (LinearPMap.le_of_le_graph hg.ge)

/-- Full original real positive-root uniqueness, without a norm factor or a
single-coordinate domain substitution. -/
theorem real_positive_roots_unique (L A C : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hpL : Positive L)
    (hA : IsSelfAdjoint A) (hpA : Positive A)
    (hC : IsSelfAdjoint C) (hpC : Positive C)
    (hsA : squaredGraph A=(L.graph : Set (H × H)))
    (hsC : squaredGraph C=(L.graph : Set (H × H))) : A=C := by
  apply complexGraph_faithful
  have ha := positiveSquareRoot_unique (complexGraph L) (complexGraph A)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hpL)
    (complexGraph_selfAdjoint A hA) (complexGraph_positive A hpA)
    (complex_squared_graph_return A L hsA)
  have hc := positiveSquareRoot_unique (complexGraph L) (complexGraph C)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hpL)
    (complexGraph_selfAdjoint C hC) (complexGraph_positive C hpC)
  exact ha.symm.trans (hc (complex_squared_graph_return C L hsC))

end QuantitativeClosures.Completion.Unbounded
