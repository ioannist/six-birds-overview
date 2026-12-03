import AccessRank.General.PaperAdditions4
import AccessRank.General.Stability
import Mathlib.Tactic

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace AccessRank.General
open Classical
universe u v w z

/-- A pointwise inclusion of a family of subspaces. -/
def familyInclusion {J : Type u} {F : J → Type v}
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℚ (F j)] (K : ∀ j, Submodule ℚ (F j)) :
    (∀ j, K j) →ₗ[ℚ] (∀ j, F j) where
  toFun x j := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def familyProjection {J : Type u} {F : J → Type v}
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℚ (F j)] (K : ∀ j, Submodule ℚ (F j)) :
    (∀ j, F j) →ₗ[ℚ] (∀ j, F j ⧸ K j) where
  toFun x j := (K j).mkQ (x j)
  map_add' _ _ := by ext j; exact map_add _ _ _
  map_smul' _ _ := by ext j; exact map_smul _ _ _

theorem familyInclusion_injective {J : Type u} {F : J → Type v}
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℚ (F j)] (K : ∀ j, Submodule ℚ (F j)) :
    Function.Injective (familyInclusion K) := by
  intro x y h
  funext j
  exact Subtype.ext (congrFun h j)

theorem familyProjection_surjective {J : Type u} {F : J → Type v}
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℚ (F j)] (K : ∀ j, Submodule ℚ (F j)) :
    Function.Surjective (familyProjection K) := by
  intro x
  choose v hv using fun j => (K j).mkQ_surjective (x j)
  exact ⟨v, funext hv⟩

theorem family_exact {J : Type u} {F : J → Type v}
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℚ (F j)] (K : ∀ j, Submodule ℚ (F j)) :
    (familyInclusion K).range = (familyProjection K).ker := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    ext j
    exact (Submodule.Quotient.mk_eq_zero _).mpr (k j).2
  · intro hx
    have hk : ∀ j, x j ∈ K j := fun j =>
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx j)
    exact ⟨fun j => ⟨x j, hk j⟩, rfl⟩

section AccessSequence
variable {P : Type u} [PartialOrder P] {V : P → Type v}
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]
    (A : AccessPresheaf V)

abbrev _root_.AccessRank.AccessPresheaf.KernelState (U : P) : Type v := (A.presentation U).readout.ker
abbrev _root_.AccessRank.AccessPresheaf.QuotientState (U : P) := (A.presentation U).accessQuotient

/-- The readout kernels with the actual restricted state maps. -/
def _root_.AccessRank.AccessPresheaf.kernelPresheaf : StatePresheaf A.KernelState where
  res h :=
    { toFun x := ⟨A.state.res h x.1, A.compatible h x.2⟩
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_smul' a x := Subtype.ext (map_smul _ _ _) }
  res_id U := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : V U →ₗ[ℚ] V U => f x.1) (A.state.res_id U)
  res_comp hXW hWU := by ext x; exact A.state.res_twice hXW hWU x.1

/-- The actual access quotients, with the already constructed induced maps. -/
def _root_.AccessRank.AccessPresheaf.quotientPresheaf : StatePresheaf A.QuotientState where
  res h := A.quotientRes h
  res_id := quotientRes_id A
  res_comp := quotientRes_comp A

variable {I : Type w} [LinearOrder I] [Fintype I] (C : FiniteCover P I)

def include0 : C.C0 (V := A.KernelState) →ₗ[ℚ] C.C0 (V := V) :=
  familyInclusion (fun i => (A.presentation (C.piece i)).readout.ker)
def include1 : C.C1 (V := A.KernelState) →ₗ[ℚ] C.C1 (V := V) :=
  familyInclusion (fun e => (A.presentation (C.overlap e)).readout.ker)
def include2 : C.C2 (V := A.KernelState) →ₗ[ℚ] C.C2 (V := V) :=
  familyInclusion (fun t => (A.presentation (C.tripleOverlap t)).readout.ker)
def project0 : C.C0 (V := V) →ₗ[ℚ] C.C0 (V := A.QuotientState) :=
  familyProjection (fun i => (A.presentation (C.piece i)).readout.ker)
def project1 : C.C1 (V := V) →ₗ[ℚ] C.C1 (V := A.QuotientState) :=
  familyProjection (fun e => (A.presentation (C.overlap e)).readout.ker)
def project2 : C.C2 (V := V) →ₗ[ℚ] C.C2 (V := A.QuotientState) :=
  familyProjection (fun t => (A.presentation (C.tripleOverlap t)).readout.ker)

theorem degreewise_short_exact :
    Function.Injective (include0 A C) ∧ Function.Surjective (project0 A C) ∧
    (include0 A C).range = (project0 A C).ker ∧
    Function.Injective (include1 A C) ∧ Function.Surjective (project1 A C) ∧
    (include1 A C).range = (project1 A C).ker ∧
    Function.Injective (include2 A C) ∧ Function.Surjective (project2 A C) ∧
    (include2 A C).range = (project2 A C).ker :=
  ⟨familyInclusion_injective _, familyProjection_surjective _, family_exact _,
    familyInclusion_injective _, familyProjection_surjective _, family_exact _,
    familyInclusion_injective _, familyProjection_surjective _, family_exact _⟩

@[simp] theorem project_include0 (x : C.C0 (V := A.KernelState)) :
    project0 A C (include0 A C x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← (degreewise_short_exact A C).2.2.1]
  exact ⟨x, rfl⟩
@[simp] theorem project_include1 (x : C.C1 (V := A.KernelState)) :
    project1 A C (include1 A C x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← (degreewise_short_exact A C).2.2.2.2.2.1]
  exact ⟨x, rfl⟩

theorem include_delta0 (x : C.C0 (V := A.KernelState)) :
    include1 A C (C.delta0 A.kernelPresheaf x) = C.delta0 A.state (include0 A C x) := rfl
theorem include_delta1 (x : C.C1 (V := A.KernelState)) :
    include2 A C (C.delta1 A.kernelPresheaf x) = C.delta1 A.state (include1 A C x) := rfl
theorem project_delta0 (x : C.C0 (V := V)) :
    project1 A C (C.delta0 A.state x) = C.delta0 A.quotientPresheaf (project0 A C x) := by
  funext e
  simp [project0, project1, familyProjection, FiniteCover.delta0,
    AccessPresheaf.quotientPresheaf, AccessPresheaf.quotientRes, Submodule.mapQ_apply]
theorem project_delta1 (x : C.C1 (V := V)) :
    project2 A C (C.delta1 A.state x) = C.delta1 A.quotientPresheaf (project1 A C x) := by
  funext t
  simp [project1, project2, familyProjection, FiniteCover.delta1,
    AccessPresheaf.quotientPresheaf, AccessPresheaf.quotientRes, Submodule.mapQ_apply]

def H0Include : C.H0 A.kernelPresheaf →ₗ[ℚ] C.H0 A.state where
  toFun x := ⟨include0 A C x.1, by
    change C.delta0 A.state (include0 A C x.1) = 0
    rw [← include_delta0, x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)
def H0Project : C.H0 A.state →ₗ[ℚ] C.H0 A.quotientPresheaf where
  toFun x := ⟨project0 A C x.1, by
    change C.delta0 A.quotientPresheaf (project0 A C x.1) = 0
    rw [← project_delta0, x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)

def closedInclude : (C.delta1 A.kernelPresheaf).ker →ₗ[ℚ] (C.delta1 A.state).ker where
  toFun x := ⟨include1 A C x.1, by
    change C.delta1 A.state (include1 A C x.1) = 0
    rw [← include_delta1, x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)
def closedProject : (C.delta1 A.state).ker →ₗ[ℚ] (C.delta1 A.quotientPresheaf).ker where
  toFun x := ⟨project1 A C x.1, by
    change C.delta1 A.quotientPresheaf (project1 A C x.1) = 0
    rw [← project_delta1, x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)

def H1Include : C.H1 A.kernelPresheaf →ₗ[ℚ] C.H1 A.state :=
  (C.delta0ToKer A.kernelPresheaf).range.liftQ
    (((C.delta0ToKer A.state).range.mkQ).comp (closedInclude A C)) (by
      rintro x ⟨k, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨include0 A C k, Subtype.ext ?_⟩
      exact (include_delta0 A C k).symm)
def H1Project : C.H1 A.state →ₗ[ℚ] C.H1 A.quotientPresheaf :=
  (C.delta0ToKer A.state).range.liftQ
    (((C.delta0ToKer A.quotientPresheaf).range.mkQ).comp (closedProject A C)) (by
      rintro x ⟨v, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨project0 A C v, Subtype.ext ?_⟩
      exact (project_delta0 A C v).symm)

@[simp] theorem H1Include_mk (k : (C.delta1 A.kernelPresheaf).ker) :
    H1Include A C (Submodule.Quotient.mk k) = Submodule.Quotient.mk (closedInclude A C k) := rfl
@[simp] theorem H1Project_mk (v : (C.delta1 A.state).ker) :
    H1Project A C (Submodule.Quotient.mk v) = Submodule.Quotient.mk (closedProject A C v) := rfl

/-- A linear section of the degree-zero quotient projection. The
connecting cohomology class will be proved independent of this choice. -/
def stateLift : C.C0 (V := A.QuotientState) →ₗ[ℚ] C.C0 (V := V) :=
  Classical.choose ((project0 A C).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (degreewise_short_exact A C).2.1))

@[simp] theorem project_stateLift (q : C.C0 (V := A.QuotientState)) :
    project0 A C (stateLift A C q) = q := by
  have h := Classical.choose_spec ((project0 A C).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (degreewise_short_exact A C).2.1))
  exact congrArg (fun f : C.C0 (V := A.QuotientState) →ₗ[ℚ] C.C0 (V := A.QuotientState) => f q) h

def connectingPair : C.H0 A.quotientPresheaf →ₗ[ℚ] C.C1 (V := A.KernelState) where
  toFun q e := ⟨C.delta0 A.state (stateLift A C q.1) e, by
    have hp : project1 A C (C.delta0 A.state (stateLift A C q.1)) = 0 := by
      rw [project_delta0, project_stateLift]
      exact q.2
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun hp e)⟩
  map_add' q r := by
    funext e
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Pi.add_apply]
  map_smul' a q := by
    funext e
    apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply]

theorem include_connectingPair (q : C.H0 A.quotientPresheaf) :
    include1 A C (connectingPair A C q) = C.delta0 A.state (stateLift A C q.1) := rfl

def connectingCocycle : C.H0 A.quotientPresheaf →ₗ[ℚ] (C.delta1 A.kernelPresheaf).ker where
  toFun q := ⟨connectingPair A C q, by
    change C.delta1 A.kernelPresheaf (connectingPair A C q) = 0
    apply (degreewise_short_exact A C).2.2.2.2.2.2.1
    rw [include_delta1, include_connectingPair, map_zero]
    exact congrArg (fun f : C.C0 (V := V) →ₗ[ℚ] C.C2 (V := V) =>
      f (stateLift A C q.1)) (C.delta1_comp_delta0 A.state)⟩
  map_add' q r := Subtype.ext (map_add _ _ _)
  map_smul' a q := Subtype.ext (map_smul _ _ _)

/-- The access connecting map on the package's actual `H0(Q)` and `H1(K)`. -/
def connecting : C.H0 A.quotientPresheaf →ₗ[ℚ] C.H1 A.kernelPresheaf :=
  (C.delta0ToKer A.kernelPresheaf).range.mkQ.comp (connectingCocycle A C)

/-- Any lift of a compatible reading family gives the same connecting
class. This also makes the formula usable without referring to the chosen
linear section in `stateLift`. -/
theorem connecting_of_lift (q : C.H0 A.quotientPresheaf) (a : C.C0 (V := V))
    (k : (C.delta1 A.kernelPresheaf).ker)
    (hp : project0 A C a = q.1) (hk : include1 A C k.1 = C.delta0 A.state a) :
    connecting A C q = Submodule.Quotient.mk k := by
  have hz : project0 A C (stateLift A C q.1 - a) = 0 := by
    rw [map_sub, project_stateLift, hp, sub_self]
  have hr : stateLift A C q.1 - a ∈ (include0 A C).range := by
    rw [(degreewise_short_exact A C).2.2.1]
    exact hz
  obtain ⟨z, hz⟩ := hr
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨z, Subtype.ext ?_⟩
  apply (degreewise_short_exact A C).2.2.2.1
  change include1 A C (C.delta0 A.kernelPresheaf z) =
    include1 A C (connectingPair A C q - k.1)
  rw [include_delta0, map_sub, include_connectingPair, hk, hz, map_sub]

theorem H0Include_injective : Function.Injective (H0Include A C) := by
  intro x y h
  apply Subtype.ext
  exact (degreewise_short_exact A C).1 (congrArg Subtype.val h)

theorem exact_H0_states : (H0Include A C).range = (H0Project A C).ker := by
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    exact Subtype.ext (project_include0 A C k.1)
  · intro hv
    have hp : project0 A C v.1 = 0 := congrArg Subtype.val hv
    have hm : v.1 ∈ (include0 A C).range := by
      rw [(degreewise_short_exact A C).2.2.1]
      exact hp
    obtain ⟨k, hk⟩ := hm
    have hclosed : C.delta0 A.kernelPresheaf k = 0 := by
      apply (degreewise_short_exact A C).2.2.2.1
      rw [include_delta0, hk, map_zero]
      exact v.2
    exact ⟨⟨k, hclosed⟩, Subtype.ext hk⟩

/-- A compatible family of readings has a compatible state lift exactly
when its connecting obstruction vanishes. -/
theorem connecting_eq_zero_iff_lift (q : C.H0 A.quotientPresheaf) :
    connecting A C q = 0 ↔ ∃ v : C.H0 A.state, H0Project A C v = q := by
  constructor
  · intro hq
    have hm : connectingCocycle A C q ∈ (C.delta0ToKer A.kernelPresheaf).range :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    obtain ⟨k, hk⟩ := hm
    have hk' : C.delta0 A.kernelPresheaf k = connectingPair A C q :=
      congrArg Subtype.val hk
    let v := stateLift A C q.1 - include0 A C k
    have hv : C.delta0 A.state v = 0 := by
      dsimp [v]
      rw [map_sub, ← include_delta0, hk', include_connectingPair, sub_self]
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    change project0 A C v = q.1
    dsimp [v]
    rw [map_sub, project_stateLift, project_include0, sub_zero]
  · rintro ⟨v, hv⟩
    have h := connecting_of_lift A C q v.1 0 (congrArg Subtype.val hv) (by
      change include1 A C (0 : C.C1 (V := A.KernelState)) = C.delta0 A.state v.1
      rw [map_zero]
      exact v.2.symm)
    simpa only [Submodule.Quotient.mk_zero] using h

theorem exact_H0_readings : (H0Project A C).range = (connecting A C).ker := by
  ext q
  exact (connecting_eq_zero_iff_lift A C q).symm

theorem H1Include_connecting (q : C.H0 A.quotientPresheaf) :
    H1Include A C (connecting A C q) = 0 := by
  change H1Include A C (Submodule.Quotient.mk (connectingCocycle A C q)) = 0
  rw [H1Include_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨stateLift A C q.1, Subtype.ext ?_⟩
  exact (include_connectingPair A C q).symm

theorem exact_H1_kernels : (connecting A C).range = (H1Include A C).ker := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact H1Include_connecting A C q
  · intro hz
    obtain ⟨k, rfl⟩ := (C.delta0ToKer A.kernelPresheaf).range.mkQ_surjective z
    change H1Include A C (Submodule.Quotient.mk k) = 0 at hz
    rw [H1Include_mk, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨a, ha⟩ := hz
    have ha' : C.delta0 A.state a = include1 A C k.1 := congrArg Subtype.val ha
    have hclosed : C.delta0 A.quotientPresheaf (project0 A C a) = 0 := by
      rw [← project_delta0, ha', project_include1]
    let q : C.H0 A.quotientPresheaf := ⟨project0 A C a, hclosed⟩
    exact ⟨q, connecting_of_lift A C q a k rfl ha'.symm⟩

theorem H1Project_H1Include (z : C.H1 A.kernelPresheaf) :
    H1Project A C (H1Include A C z) = 0 := by
  obtain ⟨k, rfl⟩ := (C.delta0ToKer A.kernelPresheaf).range.mkQ_surjective z
  change H1Project A C (H1Include A C (Submodule.Quotient.mk k)) = 0
  rw [H1Include_mk, H1Project_mk]
  have hz : closedProject A C (closedInclude A C k) = 0 :=
    Subtype.ext (project_include1 A C k.1)
  rw [hz, Submodule.Quotient.mk_zero]

/-- Exactness at `H1(V)`. The map to `H1(Q)` is the final target here;
no exactness at that endpoint or extension to `H2` is asserted. -/
theorem exact_H1_states : (H1Include A C).range = (H1Project A C).ker := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact H1Project_H1Include A C k
  · intro hz
    obtain ⟨v, rfl⟩ := (C.delta0ToKer A.state).range.mkQ_surjective z
    change H1Project A C (Submodule.Quotient.mk v) = 0 at hz
    rw [H1Project_mk, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨q, hq⟩ := hz
    have hq' : C.delta0 A.quotientPresheaf q = project1 A C v.1 := congrArg Subtype.val hq
    obtain ⟨a, ha⟩ := (degreewise_short_exact A C).2.1 q
    have hm : v.1 - C.delta0 A.state a ∈ (include1 A C).range := by
      rw [(degreewise_short_exact A C).2.2.2.2.2.1]
      change project1 A C (v.1 - C.delta0 A.state a) = 0
      rw [map_sub, project_delta0, ha, hq', sub_self]
    obtain ⟨k, hk⟩ := hm
    have hclosed : C.delta1 A.kernelPresheaf k = 0 := by
      apply (degreewise_short_exact A C).2.2.2.2.2.2.1
      rw [include_delta1, hk, map_sub, v.2, map_zero]
      have hd := congrArg (fun f : C.C0 (V := V) →ₗ[ℚ] C.C2 (V := V) => f a)
        (C.delta1_comp_delta0 A.state)
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply, sub_zero] using
        congrArg (fun x => (0 : C.C2 (V := V)) - x) hd
    refine ⟨Submodule.Quotient.mk (⟨k, hclosed⟩ : (C.delta1 A.kernelPresheaf).ker), ?_⟩
    rw [H1Include_mk]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-a, Subtype.ext ?_⟩
    change C.delta0 A.state (-a) = include1 A C k - v.1
    rw [map_neg, hk]
    abel

/-- The complete proved segment of the access exact sequence. -/
theorem access_exact_sequence :
    Function.Injective (H0Include A C) ∧
    (H0Include A C).range = (H0Project A C).ker ∧
    (H0Project A C).range = (connecting A C).ker ∧
    (connecting A C).range = (H1Include A C).ker ∧
    (H1Include A C).range = (H1Project A C).ker :=
  ⟨H0Include_injective A C, exact_H0_states A C, exact_H0_readings A C,
    exact_H1_kernels A C, exact_H1_states A C⟩

theorem access_obstruction_finrank :
    Module.finrank ℚ (C.H0 A.quotientPresheaf) - Module.finrank ℚ (H0Project A C).range =
      Module.finrank ℚ (H1Include A C).ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (connecting A C)
  rw [exact_H1_kernels, ← exact_H0_readings] at h
  omega

end AccessSequence

/-- Both matrix summands annihilating the declared relations give a
checkable sufficient condition for the exact dependence-class upper gate. -/
theorem dependence_class_of_annihilates {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (A E : Matrix m n ℚ) (N : Matrix n r ℚ)
    (hA : A * N = 0) (hE : E * N = 0) : A + E ∈ DependenceClass N := by
  change (A + E) * N = 0
  rw [Matrix.add_mul, hA, hE, add_zero]

theorem dependence_upper_gate_of_annihilates {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (A E : Matrix m n ℚ) (N : Matrix n r ℚ)
    (hA : A * N = 0) (hE : E * N = 0) :
    (A + E).rank ≤ Fintype.card n - N.rank :=
  dependence_upper_gate A E N (dependence_class_of_annihilates A E N hA hE)

end AccessRank.General

namespace AccessRank.ThresholdBridge.SignedPairs
open Classical
attribute [local instance] Classical.propDecidable
variable {n : ℕ} (D : SignedPairs n)
    (d d' : SurrogatePackaging.Dissimilarity (Fin n))

/-- A finite scale at which every distinct unordered pair is admitted. -/
def completeScale (d : SurrogatePackaging.Dissimilarity (Fin n)) : SurrogatePackaging.Scale :=
  if h : (edgeScales d).Nonempty then (edgeScales d).max' h else SurrogatePackaging.Scale.zero

theorem completeScale_admits (e : UnorderedPair n) :
    d.dist e.1.1 e.1.2 ≤ (completeScale d).val := by
  have he : distanceScale d e ∈ edgeScales d :=
    Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have h : (edgeScales d).Nonempty := ⟨_, he⟩
  change distanceScale d e ≤ completeScale d
  rw [completeScale, dif_pos h]
  exact Finset.le_max' _ _ he

theorem criticalScale_top_iff_complete : D.criticalScale d = ⊤ ↔
    ∀ b, (D.canonical d (completeScale d)).BalancedAt b := by
  constructor
  · intro h
    exact (D.criticalScale_top_iff d).mp h _
  · intro h
    apply (D.criticalScale_top_iff d).mpr
    intro t
    apply all_balanced_of_kernel_le (D.canonical d t) (D.canonical d (completeScale d)) ?_ h
    intro x hx
    dsimp only [canonical] at hx ⊢
    rw [D.mem_kernel_iff] at hx ⊢
    intro e _
    exact hx e (completeScale_admits d e)

/-- Infinity depends on the fixed complete signed graph, and therefore
is independent of the dissimilarity and of any perturbation bound. -/
theorem criticalScale_top_independent : D.criticalScale d = ⊤ ↔ D.criticalScale d' = ⊤ := by
  have hk : (D.canonical d (completeScale d)).accessPresentation.readout.ker =
      (D.canonical d' (completeScale d')).accessPresentation.readout.ker := by
    ext x
    dsimp only [canonical]
    rw [D.mem_kernel_iff, D.mem_kernel_iff]
    constructor <;> intro hx e _
    · exact hx e (completeScale_admits d e)
    · exact hx e (completeScale_admits d' e)
  rw [D.criticalScale_top_iff_complete d, D.criticalScale_top_iff_complete d']
  constructor
  · intro h
    exact all_balanced_of_kernel_le (D.canonical d' (completeScale d'))
      (D.canonical d (completeScale d)) (le_of_eq hk) h
  · intro h
    exact all_balanced_of_kernel_le (D.canonical d (completeScale d))
      (D.canonical d' (completeScale d')) (le_of_eq hk.symm) h

def shiftedScale (t : SurrogatePackaging.Scale) (η : ℚ) (hη : 0 ≤ η) :
    SurrogatePackaging.Scale := ⟨t.val + η, add_nonneg t.property hη⟩

theorem balance_of_uniform_perturbation (η : ℚ) (hη : 0 ≤ η)
    (hbound : ∀ x y : Fin n, x ≠ y → |d.dist x y - d'.dist x y| ≤ η)
    (t : SurrogatePackaging.Scale) :
    (∀ b, (D.canonical d' (shiftedScale t η hη)).BalancedAt b) →
      ∀ b, (D.canonical d t).BalancedAt b := by
  apply all_balanced_of_kernel_le (D.canonical d t)
    (D.canonical d' (shiftedScale t η hη))
  intro x hx
  dsimp only [canonical] at hx ⊢
  rw [D.mem_kernel_iff] at hx ⊢
  intro e he
  apply hx e
  have hd := (abs_le.mp (hbound e.1.1 e.1.2 (ne_of_lt e.2))).1
  change d'.dist e.1.1 e.1.2 ≤ t.val + η
  linarith

/-- Uniform perturbations preserve the finite/infinite classification.
When finite, the actual critical values differ by at most the same bound.
Nonnegativity of `η` is derived in the finite case from the supplied bound
on a distinct pair, so no extra premise is imposed on empty graphs. -/
theorem criticalScale_stability (η : ℚ)
    (hbound : ∀ x y : Fin n, x ≠ y → |d.dist x y - d'.dist x y| ≤ η) :
    (D.criticalScale d = ⊤ ∧ D.criticalScale d' = ⊤) ∨
    ∃ a b : ℚ, D.criticalScale d = (a : WithTop ℚ) ∧
      D.criticalScale d' = (b : WithTop ℚ) ∧ |a - b| ≤ η := by
  by_cases hinf : D.criticalScale d = ⊤
  · exact Or.inl ⟨hinf, (D.criticalScale_top_independent d d').mp hinf⟩
  have hinf' : D.criticalScale d' ≠ ⊤ := fun h =>
    hinf ((D.criticalScale_top_independent d d').mpr h)
  have hη : 0 ≤ η := by
    rcases D.criticalScale_distance_value d with h | ⟨x, y, hxy, _⟩
    · exact False.elim (hinf h)
    · exact (abs_nonneg _).trans (hbound x y hxy)
  obtain ⟨a, _, ha, hwa, _⟩ := D.criticalScale_least_unbalanced d hinf
  obtain ⟨b, _, hb, hwb, _⟩ := D.criticalScale_least_unbalanced d' hinf'
  have hbadA : ¬ ∀ v, (D.canonical d a).BalancedAt v := by
    intro h
    obtain ⟨v, w, hw⟩ := hwa
    exact hw (h v w)
  have hbadB : ¬ ∀ v, (D.canonical d' b).BalancedAt v := by
    intro h
    obtain ⟨v, w, hw⟩ := hwb
    exact hw (h v w)
  have hshiftB : ¬ ∀ v, (D.canonical d' (shiftedScale a η hη)).BalancedAt v := by
    intro h
    exact hbadA (D.balance_of_uniform_perturbation d d' η hη hbound a h)
  have hreverse : ∀ x y : Fin n, x ≠ y → |d'.dist x y - d.dist x y| ≤ η := by
    intro x y hxy
    simpa only [abs_sub_comm] using hbound x y hxy
  have hshiftA : ¬ ∀ v, (D.canonical d (shiftedScale b η hη)).BalancedAt v := by
    intro h
    exact hbadB (D.balance_of_uniform_perturbation d' d η hη hreverse b h)
  have hnotB := (not_congr (D.balanced_iff_lt_critical d' (shiftedScale a η hη)
    (fun _ => true))).mp hshiftB
  have hnotA := (not_congr (D.balanced_iff_lt_critical d (shiftedScale b η hη)
    (fun _ => true))).mp hshiftA
  rw [hb, WithTop.coe_lt_coe] at hnotB
  rw [ha, WithTop.coe_lt_coe] at hnotA
  have hba : b.val ≤ a.val + η := le_of_not_gt hnotB
  have hab : a.val ≤ b.val + η := le_of_not_gt hnotA
  exact Or.inr ⟨a.val, b.val, ha, hb, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem criticalScale_finite_stability (η a b : ℚ)
    (hbound : ∀ x y : Fin n, x ≠ y → |d.dist x y - d'.dist x y| ≤ η)
    (ha : D.criticalScale d = (a : WithTop ℚ))
    (hb : D.criticalScale d' = (b : WithTop ℚ)) : |a - b| ≤ η := by
  rcases D.criticalScale_stability d d' η hbound with ⟨h, _⟩ | ⟨a', b', ha', hb', h⟩
  · exact False.elim (WithTop.coe_ne_top (ha.symm.trans h))
  · have haa : a' = a := WithTop.coe_injective (ha'.symm.trans ha)
    have hbb : b' = b := WithTop.coe_injective (hb'.symm.trans hb)
    simpa only [haa, hbb] using h

end AccessRank.ThresholdBridge.SignedPairs
