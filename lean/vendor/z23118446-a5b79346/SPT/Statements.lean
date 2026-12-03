import SPT.Definitions

namespace SPT

universe u
noncomputable section
open scoped BigOperators

variable {J : Type}
variable (Cell : J → Type) [∀ j, Fintype (Cell j)] [∀ j, DecidableEq (Cell j)]
variable [∀ j, Nonempty (Cell j)]
variable (H : J → Type u) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
variable (Pcell : ∀ j, Cell j → (H j →ₗ[ℝ] H j))

/-- Actual per-column delocalization; the columns are the images of the standard basis. -/
def Delocalized (m : J → Nat) (Γ : ChannelMap (H := H) m) (kappa0 : ℝ) : Prop :=
  ∀ j c r, ‖Pcell j c (Γ j (EuclideanSpace.single r 1))‖ ^ 2 ≤
    kappa0 * cellFrac Cell j * ‖Γ j (EuclideanSpace.single r 1)‖ ^ 2

/-- Stable synthesis (a Riesz sequence), including both energy inequalities. -/
def FrameBounds (m : J → Nat) (Γ : ChannelMap (H := H) m) (alpha beta : ℝ) : Prop :=
  ∀ j a, alpha * ‖a‖ ^ 2 ≤ ‖Γ j a‖ ^ 2 ∧ ‖Γ j a‖ ^ 2 ≤ beta * ‖a‖ ^ 2

def FeasibleKappaBound (kappa0 alpha beta : ℝ) (mStar : Nat) : ℝ :=
  kappa0 * (beta / alpha) * (mStar : ℝ)

omit [∀ j, DecidableEq (Cell j)] in
lemma cellFrac_pos (j : J) : 0 < cellFrac Cell j := by
  unfold cellFrac
  positivity

/-- The finite-dimensional synthesis estimate, proved by triangle inequality and Cauchy–Schwarz. -/
lemma synthesis_cell_energy {n : Nat} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖L a‖ ^ 2 ≤ ‖a‖ ^ 2 * ∑ r, ‖L (EuclideanSpace.single r 1)‖ ^ 2 := by
  have hexp : a = ∑ r, a r • EuclideanSpace.single r 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a).symm
  have ht : ‖L a‖ ≤ ∑ r, ‖a r‖ * ‖L (EuclideanSpace.single r 1)‖ := by
    conv_lhs => rw [hexp, map_sum]
    simpa only [map_smul, norm_smul] using
      norm_sum_le (Finset.univ : Finset (Fin n))
        (fun r => a r • L (EuclideanSpace.single r 1))
  calc
    ‖L a‖ ^ 2 ≤ (∑ r, ‖a r‖ * ‖L (EuclideanSpace.single r 1)‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2
    _ ≤ (∑ r, ‖a r‖ ^ 2) * ∑ r, ‖L (EuclideanSpace.single r 1)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun r => ‖a r‖) (fun r => ‖L (EuclideanSpace.single r 1)‖)
    _ = _ := by rw [EuclideanSpace.norm_sq_eq]

/-- Convert per-cell energy inequalities to the actual max-cell concentration functional. -/
lemma kappa_le_of_cell_energy (j : J) (v : H j) (K : ℝ) (hK : 0 ≤ K)
    (hcell : ∀ c, ‖Pcell j c v‖ ^ 2 ≤ cellFrac Cell j * K * ‖v‖ ^ 2) :
    kappa (H := H) (Cell := Cell) Pcell j v ≤ K := by
  have hf := cellFrac_pos Cell j
  unfold kappa conc
  split_ifs with hz
  · simpa using hK
  · apply (div_le_iff₀ hf).2
    apply Finset.sup'_le
    intro c _
    apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).2
    nlinarith [hcell c]

/-- T-SPT-00 with proved, quantified hypotheses and explicit positivity. -/
theorem T_SPT_00
    (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (kappa0 alpha beta : ℝ) (mStar : Nat)
    (hkappa0 : 0 ≤ kappa0) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hMode : ∀ j, m j ≤ mStar)
    (hDeloc : Delocalized Cell H Pcell m Γ kappa0)
    (hFrame : FrameBounds H m Γ alpha beta)
    (j : J) (v : H j) (hvFeas : v ∈ FeasibleSet (H := H) m Γ j) :
    kappa (H := H) (Cell := Cell) Pcell j v ≤ FeasibleKappaBound kappa0 alpha beta mStar := by
  obtain ⟨a, rfl⟩ := hvFeas
  have hf := cellFrac_pos Cell j
  have hconst : 0 ≤ kappa0 * cellFrac Cell j := mul_nonneg hkappa0 hf.le
  have hsum (c : Cell j) :
      (∑ r : Fin (m j), ‖Pcell j c (Γ j (EuclideanSpace.single r 1))‖ ^ 2) ≤
        kappa0 * cellFrac Cell j * ((m j : ℝ) * beta) := by
    calc
      _ ≤ ∑ r : Fin (m j), kappa0 * cellFrac Cell j * beta := by
        apply Finset.sum_le_sum
        intro r _
        exact (hDeloc j c r).trans (mul_le_mul_of_nonneg_left
          (by simpa using (hFrame j (EuclideanSpace.single r 1)).2) hconst)
      _ = _ := by simp; ring
  have hK : 0 ≤ FeasibleKappaBound kappa0 alpha beta mStar := by
    unfold FeasibleKappaBound
    positivity
  apply kappa_le_of_cell_energy Cell H Pcell j (Γ j a) _ hK
  intro c
  have hs := synthesis_cell_energy ((Pcell j c).comp (Γ j)) a
  have hl := (hFrame j a).1
  have hm : (m j : ℝ) ≤ mStar := by exact_mod_cast hMode j
  have hA : ‖a‖ ^ 2 ≤ ‖Γ j a‖ ^ 2 / alpha := (le_div_iff₀ halpha).2 (by nlinarith)
  calc
    ‖Pcell j c (Γ j a)‖ ^ 2 ≤ ‖a‖ ^ 2 *
        (kappa0 * cellFrac Cell j * ((m j : ℝ) * beta)) :=
      hs.trans (mul_le_mul_of_nonneg_left (hsum c) (sq_nonneg _))
    _ ≤ (‖Γ j a‖ ^ 2 / alpha) *
        (kappa0 * cellFrac Cell j * ((mStar : ℝ) * beta)) := by
      apply mul_le_mul hA _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hbeta) hconst
    _ = cellFrac Cell j * FeasibleKappaBound kappa0 alpha beta mStar * ‖Γ j a‖ ^ 2 := by
      unfold FeasibleKappaBound
      ring

/-- The sharp local statement needs hypotheses only at the selected band. -/
theorem T_SPT_00_band
    (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (j : J) (kappa0 alpha beta : ℝ)
    (hkappa0 : 0 ≤ kappa0) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hDeloc : ∀ c r, ‖Pcell j c (Γ j (EuclideanSpace.single r 1))‖ ^ 2 ≤
      kappa0 * cellFrac Cell j * ‖Γ j (EuclideanSpace.single r 1)‖ ^ 2)
    (hFrame : ∀ a, alpha * ‖a‖ ^ 2 ≤ ‖Γ j a‖ ^ 2 ∧
      ‖Γ j a‖ ^ 2 ≤ beta * ‖a‖ ^ 2)
    (v : H j) (hvFeas : v ∈ FeasibleSet (H := H) m Γ j) :
    kappa (H := H) (Cell := Cell) Pcell j v ≤
      FeasibleKappaBound kappa0 alpha beta (m j) := by
  exact T_SPT_00 (J := Unit) (fun _ => Cell j) (fun _ => H j)
    (fun _ => Pcell j) (fun _ => m j) (fun _ => Γ j)
    kappa0 alpha beta (m j) hkappa0 halpha hbeta
    (fun _ => le_rfl) (fun _ => hDeloc) (fun _ => hFrame) () v hvFeas

abbrev State (H : J → Type u) := ∀ j, H j

/-- Persistence is valid for any time type, including a real interval used as a subtype. -/
theorem T_SPT_01
    {Time : Type} (m : J → Nat) (Γ : ChannelMap (H := H) m) (Kkappa : ℝ)
    (Phi : Time → State H → State H)
    (hInv : ∀ t u0, (∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) →
      (∀ j, (Phi t u0) j ∈ FeasibleSet (H := H) m Γ j))
    (hFeasBound : ∀ j (v : H j), v ∈ FeasibleSet (H := H) m Γ j →
      kappa (H := H) (Cell := Cell) Pcell j v ≤ Kkappa)
    (u0 : State H) (hFeas0 : ∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) :
    ∀ t, SPTLegal (H := H) (Cell := Cell) Pcell Kkappa (Phi t u0) := by
  intro t j _
  exact hFeasBound j ((Phi t u0) j) (hInv t u0 hFeas0 j)

/-- Compose exact invariance with the derived static bound rather than assuming the conclusion. -/
theorem T_SPT_01_from_artifacts
    {Time : Type} (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (kappa0 alpha beta : ℝ) (mStar : Nat)
    (hkappa0 : 0 ≤ kappa0) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hMode : ∀ j, m j ≤ mStar)
    (hDeloc : Delocalized Cell H Pcell m Γ kappa0)
    (hFrame : FrameBounds H m Γ alpha beta)
    (Phi : Time → State H → State H)
    (hInv : ∀ t u0, (∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) →
      (∀ j, (Phi t u0) j ∈ FeasibleSet (H := H) m Γ j))
    (u0 : State H) (hFeas0 : ∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) :
    ∀ t, SPTLegal (H := H) (Cell := Cell) Pcell
      (FeasibleKappaBound kappa0 alpha beta mStar) (Phi t u0) := by
  exact T_SPT_01 Cell H Pcell m Γ _ Phi hInv
    (T_SPT_00 Cell H Pcell m Γ kappa0 alpha beta mStar
      hkappa0 halpha hbeta hMode hDeloc hFrame) u0 hFeas0

/-- Recover the cell inequalities from the max-cell bound, including the zero case. -/
lemma cell_energy_of_kappa_le (j : J) (v : H j) (K : ℝ)
    (h : kappa (H := H) (Cell := Cell) Pcell j v ≤ K) (c : Cell j) :
    ‖Pcell j c v‖ ^ 2 ≤ cellFrac Cell j * K * ‖v‖ ^ 2 := by
  by_cases hv : ‖v‖ = 0
  · have : v = 0 := norm_eq_zero.mp hv
    simp [this]
  · have hf := cellFrac_pos Cell j
    have hc : ‖Pcell j c v‖ ^ 2 / ‖v‖ ^ 2 ≤
        conc (H := H) (Cell := Cell) Pcell j v := by
      unfold conc
      rw [if_neg hv]
      exact Finset.le_sup' (fun c => ‖Pcell j c v‖ ^ 2 / ‖v‖ ^ 2) (Finset.mem_univ c)
    have hh := (div_le_iff₀ hf).1 h
    have := (div_le_iff₀ (sq_pos_of_ne_zero hv)).1 (hc.trans hh)
    nlinarith

/-- The actual orthogonal packaging map onto the finite-dimensional synthesis range. -/
def packaging (m : J → Nat) (Γ : ChannelMap (H := H) m) (j : J) :
    H j →L[ℝ] H j := (FeasibleSet (H := H) m Γ j).starProjection

/-- Cellwise defect with the same zero convention as concentration. -/
def cellDefect (m : J → Nat) (Γ : ChannelMap (H := H) m) (j : J) (v : H j) : ℝ :=
  if ‖v‖ = 0 then 0 else
    Finset.sup' (s := (Finset.univ : Finset (Cell j))) Finset.univ_nonempty
      (fun c => ‖Pcell j c (v - packaging H m Γ j v)‖ ^ 2 / ‖v‖ ^ 2)

def RobustKappaBound (K epsilon : ℝ) : ℝ := (Real.sqrt K + Real.sqrt epsilon) ^ 2

lemma norm_le_of_energy {x y f K : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (hK : 0 ≤ K) (h : x ^ 2 ≤ f * K * y ^ 2) :
    x ≤ Real.sqrt f * Real.sqrt K * y := by
  have hpos : 0 ≤ Real.sqrt f * Real.sqrt K * y := by positivity
  have heq : (Real.sqrt f * Real.sqrt K * y) ^ 2 = f * K * y ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hK]
  nlinarith

/-- T-SPT-02 for a single band, with an actual orthogonal projector and measured defect. -/
theorem T_SPT_02_band
    (m : J → Nat) (Γ : ChannelMap (H := H) m) (K epsilon : ℝ)
    (hK : 0 ≤ K) (hepsilon : 0 ≤ epsilon)
    (hFeasBound : ∀ j (v : H j), v ∈ FeasibleSet (H := H) m Γ j →
      kappa (H := H) (Cell := Cell) Pcell j v ≤ K)
    (j : J) (v : H j)
    (hDefect : cellDefect Cell H Pcell m Γ j v ≤ epsilon * cellFrac Cell j) :
    kappa (H := H) (Cell := Cell) Pcell j v ≤ RobustKappaBound K epsilon := by
  have hf := cellFrac_pos Cell j
  apply kappa_le_of_cell_energy Cell H Pcell j v _ (sq_nonneg _)
  intro c
  by_cases hv : ‖v‖ = 0
  · have : v = 0 := norm_eq_zero.mp hv
    simp [this]
  have hpc : packaging H m Γ j v ∈ FeasibleSet (H := H) m Γ j :=
    (FeasibleSet (H := H) m Γ j).starProjection_apply_mem v
  have hpn : ‖packaging H m Γ j v‖ ≤ ‖v‖ :=
    (FeasibleSet (H := H) m Γ j).norm_starProjection_apply_le v
  have hb := cell_energy_of_kappa_le Cell H Pcell j _ K
    (hFeasBound j _ hpc) c
  have hbn := norm_le_of_energy (norm_nonneg _) (norm_nonneg _) hf.le hK hb
  have hbn' : ‖Pcell j c (packaging H m Γ j v)‖ ≤
      Real.sqrt (cellFrac Cell j) * Real.sqrt K * ‖v‖ :=
    hbn.trans (mul_le_mul_of_nonneg_left hpn (by positivity))
  have hd : ‖Pcell j c (v - packaging H m Γ j v)‖ ^ 2 ≤
      cellFrac Cell j * epsilon * ‖v‖ ^ 2 := by
    have hc : ‖Pcell j c (v - packaging H m Γ j v)‖ ^ 2 / ‖v‖ ^ 2 ≤
        cellDefect Cell H Pcell m Γ j v := by
      unfold cellDefect
      rw [if_neg hv]
      exact Finset.le_sup' (fun c => ‖Pcell j c (v - packaging H m Γ j v)‖ ^ 2 / ‖v‖ ^ 2) (Finset.mem_univ c)
    have := (div_le_iff₀ (sq_pos_of_ne_zero hv)).1 (hc.trans hDefect)
    nlinarith
  have hdn := norm_le_of_energy (norm_nonneg _) (norm_nonneg _) hf.le hepsilon hd
  have ht : ‖Pcell j c v‖ ≤ Real.sqrt (cellFrac Cell j) *
      (Real.sqrt K + Real.sqrt epsilon) * ‖v‖ := by
    calc
      _ = ‖Pcell j c (packaging H m Γ j v) +
          Pcell j c (v - packaging H m Γ j v)‖ := by rw [← map_add]; congr 2; abel
      _ ≤ ‖Pcell j c (packaging H m Γ j v)‖ +
          ‖Pcell j c (v - packaging H m Γ j v)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  simpa only [mul_pow, Real.sq_sqrt hf.le, RobustKappaBound, mul_assoc] using hsq

/-- Robust persistence on an arbitrary lifespan, using the proved static geometry. -/
theorem T_SPT_02
    {Time : Type} (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (kappa0 alpha beta epsilon : ℝ) (mStar : Nat)
    (hkappa0 : 0 ≤ kappa0) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hepsilon : 0 ≤ epsilon) (hMode : ∀ j, m j ≤ mStar)
    (hDeloc : Delocalized Cell H Pcell m Γ kappa0)
    (hFrame : FrameBounds H m Γ alpha beta)
    (trajectory : Time → State H)
    (hDefect : ∀ t j, cellDefect Cell H Pcell m Γ j (trajectory t j) ≤
      epsilon * cellFrac Cell j) :
    ∀ t, SPTLegal (H := H) (Cell := Cell) Pcell
      (RobustKappaBound (FeasibleKappaBound kappa0 alpha beta mStar) epsilon)
      (trajectory t) := by
  intro t j _
  apply T_SPT_02_band Cell H Pcell m Γ _ epsilon _ hepsilon
    (T_SPT_00 Cell H Pcell m Γ kappa0 alpha beta mStar
      hkappa0 halpha hbeta hMode hDeloc hFrame) j (trajectory t j) (hDefect t j)
  unfold FeasibleKappaBound
  positivity

/-- The physical ceiling requires contractive cell maps; the main bounds do not. -/
theorem kappa_ceiling (j : J) (v : H j)
    (hContract : ∀ c, ‖Pcell j c v‖ ≤ ‖v‖) :
    kappa (H := H) (Cell := Cell) Pcell j v ≤ 1 / cellFrac Cell j := by
  have hf := cellFrac_pos Cell j
  apply kappa_le_of_cell_energy Cell H Pcell j v _ (by positivity)
  intro c
  have h := pow_le_pow_left₀ (norm_nonneg _) (hContract c) 2
  simpa [one_div, mul_inv_cancel₀ hf.ne'] using h

/-- A literal cell-supported vector reaches the ceiling (FM-DELOC). -/
theorem cell_localized_kappa (j : J) (v : H j) (hv : v ≠ 0)
    (c : Cell j) (hc : Pcell j c v = v)
    (hContract : ∀ d, ‖Pcell j d v‖ ≤ ‖v‖) :
    kappa (H := H) (Cell := Cell) Pcell j v = 1 / cellFrac Cell j := by
  apply le_antisymm (kappa_ceiling Cell H Pcell j v hContract)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hconc : 1 ≤ conc (H := H) (Cell := Cell) Pcell j v := by
    unfold conc
    rw [if_neg hn]
    have h := Finset.le_sup' (fun d => ‖Pcell j d v‖ ^ 2 / ‖v‖ ^ 2)
      (Finset.mem_univ c)
    simpa [hc, (sq_pos_of_ne_zero hn).ne'] using h
  exact div_le_div_of_nonneg_right hconc (cellFrac_pos Cell j).le

/-- Persistence with the paper's individual band constants and any dominating global envelope. -/
theorem T_SPT_01_bandwise
    {Time : Type} (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (kappa0 alpha beta : J → ℝ) (K : ℝ)
    (hkappa0 : ∀ j, 0 ≤ kappa0 j) (halpha : ∀ j, 0 < alpha j)
    (hbeta : ∀ j, 0 ≤ beta j)
    (hDeloc : ∀ j c r, ‖Pcell j c (Γ j (EuclideanSpace.single r 1))‖ ^ 2 ≤
      kappa0 j * cellFrac Cell j * ‖Γ j (EuclideanSpace.single r 1)‖ ^ 2)
    (hFrame : ∀ j a, alpha j * ‖a‖ ^ 2 ≤ ‖Γ j a‖ ^ 2 ∧
      ‖Γ j a‖ ^ 2 ≤ beta j * ‖a‖ ^ 2)
    (hEnvelope : ∀ j, FeasibleKappaBound (kappa0 j) (alpha j) (beta j) (m j) ≤ K)
    (Phi : Time → State H → State H)
    (hInv : ∀ t u0, (∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) →
      (∀ j, (Phi t u0) j ∈ FeasibleSet (H := H) m Γ j))
    (u0 : State H) (hFeas0 : ∀ j, u0 j ∈ FeasibleSet (H := H) m Γ j) :
    (∀ t j, kappa (H := H) (Cell := Cell) Pcell j (Phi t u0 j) ≤
      FeasibleKappaBound (kappa0 j) (alpha j) (beta j) (m j)) ∧
    (∀ t, SPTLegal (H := H) (Cell := Cell) Pcell K (Phi t u0)) := by
  have hb : ∀ t j, kappa (H := H) (Cell := Cell) Pcell j (Phi t u0 j) ≤
      FeasibleKappaBound (kappa0 j) (alpha j) (beta j) (m j) := by
    intro t j
    exact T_SPT_00_band Cell H Pcell m Γ j (kappa0 j) (alpha j) (beta j)
      (hkappa0 j) (halpha j) (hbeta j) (hDeloc j) (hFrame j)
      (Phi t u0 j) (hInv t u0 hFeas0 j)
  exact ⟨hb, fun t j _ => (hb t j).trans (hEnvelope j)⟩

/-- Robust persistence with individual band diagnostics (including the global maximum envelope). -/
theorem T_SPT_02_bandwise
    {Time : Type} (m : J → Nat) (Γ : ChannelMap (H := H) m)
    (kappa0 alpha beta : J → ℝ) (K epsilon : ℝ)
    (hK : 0 ≤ K) (hepsilon : 0 ≤ epsilon)
    (hkappa0 : ∀ j, 0 ≤ kappa0 j) (halpha : ∀ j, 0 < alpha j)
    (hbeta : ∀ j, 0 ≤ beta j)
    (hDeloc : ∀ j c r, ‖Pcell j c (Γ j (EuclideanSpace.single r 1))‖ ^ 2 ≤
      kappa0 j * cellFrac Cell j * ‖Γ j (EuclideanSpace.single r 1)‖ ^ 2)
    (hFrame : ∀ j a, alpha j * ‖a‖ ^ 2 ≤ ‖Γ j a‖ ^ 2 ∧
      ‖Γ j a‖ ^ 2 ≤ beta j * ‖a‖ ^ 2)
    (hEnvelope : ∀ j, FeasibleKappaBound (kappa0 j) (alpha j) (beta j) (m j) ≤ K)
    (trajectory : Time → State H)
    (hDefect : ∀ t j, cellDefect Cell H Pcell m Γ j (trajectory t j) ≤
      epsilon * cellFrac Cell j) :
    ∀ t, SPTLegal (H := H) (Cell := Cell) Pcell (RobustKappaBound K epsilon)
      (trajectory t) := by
  intro t j _
  apply T_SPT_02_band Cell H Pcell m Γ K epsilon hK hepsilon _ j (trajectory t j)
    (hDefect t j)
  intro j v hv
  exact (T_SPT_00_band Cell H Pcell m Γ j (kappa0 j) (alpha j) (beta j)
    (hkappa0 j) (halpha j) (hbeta j) (hDeloc j) (hFrame j) v hv).trans (hEnvelope j)

end
end SPT
