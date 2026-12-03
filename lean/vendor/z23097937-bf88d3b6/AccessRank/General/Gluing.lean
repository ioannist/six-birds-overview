import AccessRank.General.Induced
import AccessRank.Reconstruction
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace AccessRank.General

variable {P : Type} [PartialOrder P] {I : Type}
    [LinearOrder I] [Fintype I] {V : P → Type}
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]
    (S : StatePresheaf V) (C : FiniteCover P I)

/-- T2.2: dimension of compatible local families, for the exact declared
pair set and overlap spaces. -/
theorem H0_dimension :
    Module.finrank ℚ (C.H0 S) + Module.finrank ℚ (C.delta0 S).range =
      ∑ i : I, Module.finrank ℚ (V (C.piece i)) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (C.delta0 S)
  rw [Module.finrank_pi_fintype] at hr
  exact (add_comm _ _).trans hr

/-- T2.2 in the catalog's subtractive form. -/
theorem H0_dimension_sub :
    Module.finrank ℚ (C.H0 S) =
      (∑ i : I, Module.finrank ℚ (V (C.piece i))) -
        Module.finrank ℚ (C.delta0 S).range := by
  have h := H0_dimension S C
  omega

variable {W : Type} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (B : CandidateWhole S C W)

/-- T2.3: separation plus equality of dimensions is exactly linear
reconstruction isomorphism. -/
theorem reconstruction_iso_iff :
    (Function.Bijective B.reconstruction) ↔
      B.reconstruction.ker = ⊥ ∧
        Module.finrank ℚ W = Module.finrank ℚ (C.H0 S) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · exact LinearMap.ker_eq_bot.mpr hinj
    · exact (LinearEquiv.ofBijective B.reconstruction ⟨hinj, hsurj⟩).finrank_eq
  · rintro ⟨hker, hdim⟩
    have hinj : Function.Injective B.reconstruction :=
      LinearMap.ker_eq_bot.mp hker
    have hr := LinearMap.finrank_range_add_finrank_ker B.reconstruction
    rw [hker] at hr
    simp at hr
    have htop : B.reconstruction.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      omega
    exact ⟨hinj, LinearMap.range_eq_top.mp htop⟩

/-- T2.3: the ambient readout `R = ι ∘ r` into all degree-zero cochains. -/
def ambientReconstruction : W →ₗ[ℚ] C.C0 (V := V) where
  toFun x := (B.reconstruction x).1
  map_add' x y := by
    change (B.reconstruction (x + y)).1 =
      (B.reconstruction x).1 + (B.reconstruction y).1
    simp
  map_smul' c x := by
    change (B.reconstruction (c • x)).1 = c • (B.reconstruction x).1
    simp

/-- T2.3: a local family is compatible precisely when its pair defect
vanishes. -/
def compatibleFamily (a : C.C0 (V := V)) : Prop := a ∈ (C.delta0 S).ker

/-- T2.3 / J6: the imported normal form gives exactly one of the four
statuses for every local family under the actual reconstruction map. -/
theorem status_normal_form (a : C.C0 (V := V)) :
    (compatibleFamily S C a →
      (SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.Globalizes
        (ambientReconstruction S C B) a ↔
       SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.InDeclaredImage
        (ambientReconstruction S C B) a)) ∧
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.ExactlyOneStatus
      (compatibleFamily S C) (ambientReconstruction S C B) a := by
  apply SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.local_global_obstruction_normal_form
  intro x
  exact (B.reconstruction x).2

/-- T2.3: the first status is exactly failure of overlap compatibility. -/
theorem overlapInconsistent_iff (a : C.C0 (V := V)) :
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds
      (compatibleFamily S C) (ambientReconstruction S C B) a
      .overlapInconsistent ↔ a ∉ (C.delta0 S).ker := by
  rfl

/-- T2.3: the second status is a compatible family outside the image of r. -/
theorem compatibleNonGlobal_iff (a : C.C0 (V := V)) :
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds
      (compatibleFamily S C) (ambientReconstruction S C B) a
      .compatibleNonGlobal ↔
      a ∈ (C.delta0 S).ker ∧ ¬ ∃ w : W, (B.reconstruction w).1 = a := by
  rfl

/-- T2.3: exact global status means a unique reconstruction preimage. -/
theorem globalExact_iff (a : C.C0 (V := V)) :
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds
      (compatibleFamily S C) (ambientReconstruction S C B) a .globalExact ↔
      ∃ w : W, (B.reconstruction w).1 = a ∧
        ∀ w' : W, (B.reconstruction w').1 = a → w' = w := by
  rfl

/-- T2.3: ambiguity is exactly an attained family together with a nonzero
invisible direction in the candidate whole. -/
theorem globalAmbiguous_iff (a : C.C0 (V := V)) :
    SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds
      (compatibleFamily S C) (ambientReconstruction S C B) a .globalAmbiguous ↔
      (∃ w : W, (B.reconstruction w).1 = a) ∧ B.reconstruction.ker ≠ ⊥ := by
  constructor
  · rintro ⟨w₁, w₂, hw₁, hw₂, hne⟩
    refine ⟨⟨w₁, hw₁⟩, ?_⟩
    intro hk
    have hinj := LinearMap.ker_eq_bot.mp hk
    apply hne
    apply hinj
    exact Subtype.ext (hw₁.trans hw₂.symm)
  · rintro ⟨⟨w, hw⟩, hk⟩
    obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    refine ⟨w + z, w, ?_, hw, ?_⟩
    · change (B.reconstruction (w + z)).1 = a
      have hz0 : B.reconstruction z = 0 := hz
      rw [map_add, hz0]
      simpa using hw
    · intro he
      apply hn
      exact add_left_cancel (he.trans (add_zero w).symm)

/-- T2.3: every compatible family has an exact global filler exactly when
the reconstruction map is a linear isomorphism. -/
theorem reconstruction_iso_iff_every_globalExact :
    Function.Bijective B.reconstruction ↔
      ∀ a : C.C0 (V := V), compatibleFamily S C a →
        SixBirdsMetaMath.FoundationsIV.Transport.LocalGlobalObstruction.StatusHolds
          (compatibleFamily S C) (ambientReconstruction S C B) a .globalExact := by
  constructor
  · rintro ⟨hinj, hsurj⟩ a ha
    let a0 : C.H0 S := ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hsurj a0
    refine ⟨w, congrArg Subtype.val hw, ?_⟩
    intro w' hw'
    apply hinj
    apply Subtype.ext
    exact hw'.trans (congrArg Subtype.val hw).symm
  · intro h
    constructor
    · intro x y heq
      have hstatus := h (B.reconstruction x).1 (B.reconstruction x).2
      rcases hstatus with ⟨w, hw, huniq⟩
      exact (huniq x rfl).trans (huniq y (congrArg Subtype.val heq).symm).symm
    · intro a
      obtain ⟨w, hw, _⟩ := h a.1 a.2
      exact ⟨w, Subtype.ext hw⟩

end AccessRank.General
