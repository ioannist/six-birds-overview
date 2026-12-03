import MemoryMonoid.MinimumRankIdeal

universe u

namespace MemoryMonoid

/-- A finite local subgroup contained in a declared transformation monoid.  Its
identity may be a proper idempotent rather than the identity on the full
predictive carrier. -/
structure LocalGroupWitness
    {α : Type u}
    (S : TransformationMonoid α) where
  Carrier : Transformation α → Prop
  unit : Transformation α
  unit_carrier : Carrier unit
  carrier_mem : ∀ L, Carrier L → S.Mem L
  comp_carrier :
    ∀ {before after}, Carrier before → Carrier after →
      Carrier (Transformation.comp after before)
  unit_left : ∀ {L}, Carrier L → Transformation.comp unit L = L
  unit_right : ∀ {L}, Carrier L → Transformation.comp L unit = L
  inverse : Transformation α → Transformation α
  inverse_carrier : ∀ {L}, Carrier L → Carrier (inverse L)
  inverse_left :
    ∀ {L}, Carrier L → Transformation.comp (inverse L) L = unit
  inverse_right :
    ∀ {L}, Carrier L → Transformation.comp L (inverse L) = unit

namespace LocalGroupWitness

/-- A local group is nontrivial when it contains an element different from its
local identity. -/
def Nontrivial
    {α : Type u}
    {S : TransformationMonoid α}
    (G : LocalGroupWitness S) : Prop :=
  ∃ L, G.Carrier L ∧ L ≠ G.unit

/-- Every action in the local group lies in the minimum-rank ideal. -/
def AtMinimumRank
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (G : LocalGroupWitness S) : Prop :=
  ∀ L, G.Carrier L → MinimumRankElement D L

/-- Positive powers of a local-group element remain in its carrier. -/
theorem iterate_carrier
    {α : Type u}
    {S : TransformationMonoid α}
    (G : LocalGroupWitness S)
    {L : Transformation α}
    (hL : G.Carrier L)
    {n : Nat}
    (hn : 0 < n) :
    G.Carrier (Transformation.iterate L n) := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simpa [Transformation.iterate]
      | succ n =>
          rw [Transformation.iterate_succ]
          exact G.comp_carrier hL (ih (by omega))

/-- Left cancellation inside the represented local group. -/
theorem cancel_after
    {α : Type u}
    {S : TransformationMonoid α}
    (G : LocalGroupWitness S)
    {a b c : Transformation α}
    (ha : G.Carrier a)
    (hb : G.Carrier b)
    (hc : G.Carrier c)
    (hEq : Transformation.comp a b = Transformation.comp a c) :
    b = c := by
  calc
    b = Transformation.comp G.unit b := (G.unit_left hb).symm
    _ = Transformation.comp (Transformation.comp (G.inverse a) a) b := by
      rw [G.inverse_left ha]
    _ = Transformation.comp (G.inverse a) (Transformation.comp a b) := by
      exact Transformation.comp_assoc (G.inverse a) a b
    _ = Transformation.comp (G.inverse a) (Transformation.comp a c) := by
      rw [hEq]
    _ = Transformation.comp (Transformation.comp (G.inverse a) a) c := by
      exact (Transformation.comp_assoc (G.inverse a) a c).symm
    _ = Transformation.comp G.unit c := by rw [G.inverse_left ha]
    _ = c := G.unit_left hc

end LocalGroupWitness

/-- Existence of a nontrivial local subgroup. -/
def HasNontrivialLocalGroup
    {α : Type u}
    (S : TransformationMonoid α) : Prop :=
  ∃ G : LocalGroupWitness S, G.Nontrivial

/-- Existence of a nontrivial local subgroup inside the minimum-rank ideal. -/
def HasKernelGroup
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) : Prop :=
  ∃ G : LocalGroupWitness S, G.Nontrivial ∧ G.AtMinimumRank (D := D)

/-- Kernel coherence is a special case of local group-bearing behavior. -/
theorem hasKernelGroup_implies_hasNontrivialLocalGroup
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (hKernel : HasKernelGroup D) :
    HasNontrivialLocalGroup S := by
  rcases hKernel with ⟨G, hNontrivial, hMinimum⟩
  exact ⟨G, hNontrivial⟩

/-- A periodic element at minimum rank.  The finite cyclic group supplied by
MM-T3 then lies entirely in the minimum-rank ideal. -/
def HasMinimumRankPeriodicElement
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) : Prop :=
  ∃ L, MinimumRankElement D L ∧
    ∃ C : HeightPeriodCertificate L, 1 < C.period

/-- A minimum-rank periodic element is, in particular, a periodic element of
the whole monoid. -/
theorem hasMinimumRankPeriodic_implies_hasPeriodic
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    {D : MinimumRankData S}
    (h : HasMinimumRankPeriodicElement D) :
    HasPeriodicElement S := by
  rcases h with ⟨L, hMinimum, C, hPeriod⟩
  exact ⟨L, hMinimum.1, C, hPeriod⟩

/-- Periodicity propagates after the canonical height. -/
theorem iterate_add_period_from_height
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (n : Nat) :
    Transformation.iterate L (C.height + n + C.period) =
      Transformation.iterate L (C.height + n) := by
  calc
    Transformation.iterate L (C.height + n + C.period) =
        Transformation.iterate L (C.height + C.period + n) := by
          apply congrArg (Transformation.iterate L)
          omega
    _ = Transformation.comp
          (Transformation.iterate L n)
          (Transformation.iterate L (C.height + C.period)) :=
        Transformation.iterate_add L (C.height + C.period) n
    _ = Transformation.comp
          (Transformation.iterate L n)
          (Transformation.iterate L C.height) := by rw [C.recurrence]
    _ = Transformation.iterate L (C.height + n) :=
        (Transformation.iterate_add L C.height n).symm

/-- Adding any multiple of the period after the height leaves the power
unchanged. -/
theorem iterate_add_period_multiple_from_height
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (n k : Nat) :
    Transformation.iterate L (C.height + n + k * C.period) =
      Transformation.iterate L (C.height + n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        Transformation.iterate L
            (C.height + n + (k + 1) * C.period) =
          Transformation.iterate L
            (C.height + (n + k * C.period) + C.period) := by
              apply congrArg (Transformation.iterate L)
              simp only [Nat.succ_mul]
              omega
        _ = Transformation.iterate L
            (C.height + (n + k * C.period)) :=
          iterate_add_period_from_height C (n + k * C.period)
        _ = Transformation.iterate L (C.height + n + k * C.period) := by
          apply congrArg (Transformation.iterate L)
          omega
        _ = Transformation.iterate L (C.height + n) := ih

/-- Past the height, adding a period-divisible exponent does not change a
power. -/
theorem iterate_add_of_period_dvd
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    {base increment : Nat}
    (hBase : C.height ≤ base)
    (hDvd : C.period ∣ increment) :
    Transformation.iterate L (base + increment) =
      Transformation.iterate L base := by
  rcases hDvd with ⟨k, rfl⟩
  have hBaseEq : C.height + (base - C.height) = base :=
    Nat.add_sub_of_le hBase
  calc
    Transformation.iterate L (base + C.period * k) =
        Transformation.iterate L
          (C.height + (base - C.height) + k * C.period) := by
            apply congrArg (Transformation.iterate L)
            rw [Nat.mul_comm C.period k, hBaseEq]
    _ = Transformation.iterate L (C.height + (base - C.height)) :=
      iterate_add_period_multiple_from_height C (base - C.height) k
    _ = Transformation.iterate L base := by rw [hBaseEq]

/-- Candidate exponents for the ambient local identity. -/
def LocalGroupStartCandidate
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (e : Nat) : Prop :=
  C.height ≤ e ∧ C.period ∣ e

theorem localGroupStartCandidate_nonempty
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    ∃ e, LocalGroupStartCandidate C e := by
  refine ⟨(C.height + 1) * C.period, ?_, ?_⟩
  · have hLe : C.height + 1 ≤ (C.height + 1) * C.period :=
      Nat.le_mul_of_pos_right (C.height + 1) C.period_pos
    omega
  · exact ⟨C.height + 1, by simp [Nat.mul_comm]⟩

/-- The least multiple of the certified period which is not below the
canonical height.  Existence follows from a concrete larger multiple; the
choice itself is the well-ordered minimum, not merely a convenient bound. -/
noncomputable def localGroupStart
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) : Nat :=
  by
    classical
    exact Nat.find (localGroupStartCandidate_nonempty C)

/-- The canonical height is no larger than the ambient group start. -/
theorem height_le_localGroupStart
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    C.height ≤ localGroupStart C := by
  classical
  unfold localGroupStart
  exact (Nat.find_spec (localGroupStartCandidate_nonempty C)).1

theorem period_dvd_localGroupStart
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L) :
    C.period ∣ localGroupStart C := by
  classical
  unfold localGroupStart
  exact (Nat.find_spec (localGroupStartCandidate_nonempty C)).2

/-- `localGroupStart` is the least period multiple satisfying the height
bound. -/
theorem localGroupStart_le_of_height_le_of_period_dvd
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    {e : Nat}
    (hHeight : C.height ≤ e)
    (hPeriod : C.period ∣ e) :
    localGroupStart C ≤ e := by
  classical
  unfold localGroupStart
  exact Nat.find_min' (localGroupStartCandidate_nonempty C) ⟨hHeight, hPeriod⟩

/-- The standard additive complement makes an exponent divisible by the
positive period. -/
theorem period_dvd_add_complement
    {α : Type u}
    {L : Transformation α}
    (C : HeightPeriodCertificate L)
    (n : Nat) :
    C.period ∣ n + (C.period - n % C.period) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases hZero : n % C.period = 0
  · simp [hZero]
  · have hlt := Nat.mod_lt n C.period_pos
    have hComplementLt : C.period - n % C.period < C.period := by omega
    rw [Nat.mod_eq_of_lt hComplementLt]
    have hSum : n % C.period + (C.period - n % C.period) = C.period :=
      Nat.add_sub_of_le (Nat.le_of_lt hlt)
    rw [hSum, Nat.mod_self]

/-- The powers past a canonical positive period multiple form an ambient
local group inside every monoid containing `L`. -/
noncomputable def canonicalPowerLocalGroup
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    LocalGroupWitness S := by
  classical
  let start := localGroupStart C
  let carrier : Transformation α → Prop := fun K =>
    ∃ n, K = Transformation.iterate L (start + n)
  exact {
    Carrier := carrier
    unit := Transformation.iterate L start
    unit_carrier := ⟨0, by simp⟩
    carrier_mem := by
      intro K hK
      rcases hK with ⟨n, rfl⟩
      exact S.iterate_mem hL (start + n)
    comp_carrier := by
      intro before after hBefore hAfter
      rcases hBefore with ⟨a, rfl⟩
      rcases hAfter with ⟨b, rfl⟩
      refine ⟨a + start + b, ?_⟩
      calc
        Transformation.comp
            (Transformation.iterate L (start + b))
            (Transformation.iterate L (start + a)) =
          Transformation.iterate L ((start + a) + (start + b)) :=
            (Transformation.iterate_add L (start + a) (start + b)).symm
        _ = Transformation.iterate L (start + (a + start + b)) := by
          apply congrArg (Transformation.iterate L)
          omega
    unit_left := by
      intro K hK
      rcases hK with ⟨n, rfl⟩
      calc
        Transformation.comp
            (Transformation.iterate L start)
            (Transformation.iterate L (start + n)) =
          Transformation.iterate L ((start + n) + start) :=
            (Transformation.iterate_add L (start + n) start).symm
        _ = Transformation.iterate L (start + n) :=
          iterate_add_of_period_dvd C
            (Nat.le_trans (height_le_localGroupStart C)
              (Nat.le_add_right start n))
            (period_dvd_localGroupStart C)
    unit_right := by
      intro K hK
      rcases hK with ⟨n, rfl⟩
      calc
        Transformation.comp
            (Transformation.iterate L (start + n))
            (Transformation.iterate L start) =
          Transformation.iterate L (start + (start + n)) :=
            (Transformation.iterate_add L start (start + n)).symm
        _ = Transformation.iterate L ((start + n) + start) := by
          apply congrArg (Transformation.iterate L)
          omega
        _ = Transformation.iterate L (start + n) :=
          iterate_add_of_period_dvd C
            (Nat.le_trans (height_le_localGroupStart C)
              (Nat.le_add_right start n))
            (period_dvd_localGroupStart C)
    inverse := fun K =>
      if hK : carrier K then
        Transformation.iterate L
          (start + (C.period - (Classical.choose hK) % C.period))
      else Transformation.iterate L start
    inverse_carrier := by
      intro K hK
      rw [dif_pos hK]
      exact ⟨C.period - (Classical.choose hK) % C.period, rfl⟩
    inverse_left := by
      intro K hK
      rw [dif_pos hK]
      let n := Classical.choose hK
      have hKPower : K = Transformation.iterate L (start + n) :=
        Classical.choose_spec hK
      change Transformation.comp
          (Transformation.iterate L
            (start + (C.period - n % C.period))) K = _
      calc
        Transformation.comp
            (Transformation.iterate L
              (start + (C.period - n % C.period)))
            K =
          Transformation.comp
            (Transformation.iterate L
              (start + (C.period - n % C.period)))
            (Transformation.iterate L (start + n)) := by rw [hKPower]
        _ =
          Transformation.iterate L
            ((start + n) + (start + (C.period - n % C.period))) :=
              (Transformation.iterate_add L (start + n)
                (start + (C.period - n % C.period))).symm
        _ = Transformation.iterate L
            (start + (n + start + (C.period - n % C.period))) := by
              apply congrArg (Transformation.iterate L)
              omega
        _ = Transformation.iterate L start := by
          apply iterate_add_of_period_dvd C
          · exact height_le_localGroupStart C
          · have hDvd := Nat.dvd_add (period_dvd_add_complement C n)
                (period_dvd_localGroupStart C)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDvd
    inverse_right := by
      intro K hK
      rw [dif_pos hK]
      let n := Classical.choose hK
      have hKPower : K = Transformation.iterate L (start + n) :=
        Classical.choose_spec hK
      change Transformation.comp K
          (Transformation.iterate L
            (start + (C.period - n % C.period))) = _
      calc
        Transformation.comp
            K
            (Transformation.iterate L
              (start + (C.period - n % C.period))) =
          Transformation.comp
            (Transformation.iterate L (start + n))
            (Transformation.iterate L
              (start + (C.period - n % C.period))) := by rw [hKPower]
        _ =
          Transformation.iterate L
            ((start + (C.period - n % C.period)) + (start + n)) :=
              (Transformation.iterate_add L
                (start + (C.period - n % C.period)) (start + n)).symm
        _ = Transformation.iterate L
            (start + (n + start + (C.period - n % C.period))) := by
              apply congrArg (Transformation.iterate L)
              omega
        _ = Transformation.iterate L start := by
          apply iterate_add_of_period_dvd C
          · exact height_le_localGroupStart C
          · have hDvd := Nat.dvd_add (period_dvd_add_complement C n)
                (period_dvd_localGroupStart C)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDvd
  }

/-- The ambient carrier underlying the canonical positive-power local group. -/
abbrev CanonicalAmbientPowerCarrier
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :=
  {K : Transformation α // (canonicalPowerLocalGroup hL C).Carrier K}

/-- The ambient power beginning at the least stable period multiple and
indexed by one canonical residue. -/
noncomputable def ambientResiduePower
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (k : Fin C.period) : CanonicalAmbientPowerCarrier hL C :=
  ⟨Transformation.iterate L (localGroupStart C + k.1), ⟨k.1, rfl⟩⟩

/-- Distinct canonical residues give distinct ambient transformations.  The
proof restricts an alleged equality to the eventual image and uses the exact
order of its permutation. -/
theorem ambientResiduePower_injective
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    Function.Injective (ambientResiduePower hL C) := by
  classical
  intro a b hEq
  apply Fin.ext
  have hIterate := congrArg Subtype.val hEq
  have hPowers := eventualPermutation_pow_eq_of_iterate_eq C hIterate
  have hStartOne :
      (eventualPermutation C) ^ localGroupStart C = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, eventualPermutation_orderOf]
    exact period_dvd_localGroupStart C
  have hResidues :
      (eventualPermutation C) ^ a.1 = (eventualPermutation C) ^ b.1 := by
    calc
      (eventualPermutation C) ^ a.1 =
          1 * (eventualPermutation C) ^ a.1 := (one_mul _).symm
      _ = (eventualPermutation C) ^ localGroupStart C *
          (eventualPermutation C) ^ a.1 := by rw [hStartOne]
      _ = (eventualPermutation C) ^ (localGroupStart C + a.1) :=
        (pow_add _ _ _).symm
      _ = (eventualPermutation C) ^ (localGroupStart C + b.1) := hPowers
      _ = (eventualPermutation C) ^ localGroupStart C *
          (eventualPermutation C) ^ b.1 := pow_add _ _ _
      _ = 1 * (eventualPermutation C) ^ b.1 := by rw [hStartOne]
      _ = (eventualPermutation C) ^ b.1 := one_mul _
  exact (pow_injOn_Iio_orderOf (x := eventualPermutation C))
    (by rw [eventualPermutation_orderOf C]; exact a.2)
    (by rw [eventualPermutation_orderOf C]; exact b.2)
    hResidues

/-- Every ambient power has a unique representative among the residues
`0 ≤ k < period`. -/
theorem ambientResiduePower_surjective
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    Function.Surjective (ambientResiduePower hL C) := by
  classical
  intro K
  rcases K.2 with ⟨n, hK⟩
  let k : Fin C.period := ⟨n % C.period, Nat.mod_lt n C.period_pos⟩
  refine ⟨k, Subtype.ext ?_⟩
  change Transformation.iterate L (localGroupStart C + n % C.period) = K.1
  rw [hK]
  have hArithmetic :
      localGroupStart C + n =
        (localGroupStart C + n % C.period) + C.period * (n / C.period) := by
    have hDivision := Nat.mod_add_div n C.period
    omega
  have hPeriodic := iterate_add_of_period_dvd C
    (base := localGroupStart C + n % C.period)
    (increment := C.period * (n / C.period))
    (Nat.le_trans (height_le_localGroupStart C)
      (Nat.le_add_right (localGroupStart C) (n % C.period)))
    ⟨n / C.period, rfl⟩
  rw [← hArithmetic] at hPeriodic
  exact hPeriodic.symm

/-- Exact residue parametrization of the ambient cyclic power carrier. -/
noncomputable def ambientResidueEquiv
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    Fin C.period ≃ CanonicalAmbientPowerCarrier hL C :=
  Equiv.ofBijective (ambientResiduePower hL C)
    ⟨ambientResiduePower_injective hL C,
      ambientResiduePower_surjective hL C⟩

/-- The ambient canonical power carrier has exactly the certified period many
elements. -/
theorem canonicalAmbientPowerCarrier_card
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    Nat.card (CanonicalAmbientPowerCarrier hL C) = C.period := by
  rw [← Nat.card_congr (ambientResidueEquiv hL C)]
  simp

/-- Explicit equivalence between the ambient residue-parametrized power
carrier and the existing cyclic subgroup of the eventual-image permutation. -/
noncomputable def ambientPowerEquivEventualCyclic
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    CanonicalAmbientPowerCarrier hL C ≃ CanonicalCyclicLocalGroup C :=
  (ambientResidueEquiv hL C).symm.trans
    ((finCongr (eventualPermutation_orderOf C).symm).trans
      (finEquivZPowers (isOfFinOrder_of_finite (eventualPermutation C))))

/-- The ambient/eventual equivalence sends the residue-`k` ambient power to
the `k`th power of the eventual permutation. -/
theorem ambientPowerEquivEventualCyclic_apply_residue
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (k : Fin C.period) :
    (ambientPowerEquivEventualCyclic hL C (ambientResiduePower hL C k)).1 =
      (eventualPermutation C) ^ k.1 := by
  classical
  simp [ambientPowerEquivEventualCyclic, ambientResidueEquiv,
    finEquivZPowers_apply]

/-- The explicit ambient/eventual equivalence is literally restriction of the
ambient transformation to the eventual image. -/
theorem ambientPowerEquivEventualCyclic_restricts
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (K : CanonicalAmbientPowerCarrier hL C)
    (x : EventualImage C) :
    ((ambientPowerEquivEventualCyclic hL C K).1 x).1 = K.1 x.1 := by
  classical
  let k := (ambientResidueEquiv hL C).symm K
  have hK : ambientResiduePower hL C k = K :=
    (ambientResidueEquiv hL C).apply_symm_apply K
  have hStartOne :
      (eventualPermutation C) ^ localGroupStart C = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, eventualPermutation_orderOf]
    exact period_dvd_localGroupStart C
  have hPermEq :
      (eventualPermutation C) ^ (localGroupStart C + k.1) =
        (eventualPermutation C) ^ k.1 := by
    rw [pow_add, hStartOne, one_mul]
  have hVal := congrArg
    (fun p : Equiv.Perm (EventualImage C) => (p x).1) hPermEq
  change
    (((stableImagePermutation L C.height C.image_stable) ^
        (localGroupStart C + k.1)) x).1 =
      (((stableImagePermutation L C.height C.image_stable) ^ k.1) x).1 at hVal
  rw [stableImagePermutation_pow_val, stableImagePermutation_pow_val] at hVal
  calc
    ((ambientPowerEquivEventualCyclic hL C K).1 x).1 =
        ((ambientPowerEquivEventualCyclic hL C
          (ambientResiduePower hL C k)).1 x).1 := by rw [hK]
    _ = (((eventualPermutation C) ^ k.1) x).1 := by
      rw [ambientPowerEquivEventualCyclic_apply_residue]
    _ = Transformation.iterate L k.1 x.1 :=
      stableImagePermutation_pow_val L C.height C.image_stable k.1 x
    _ = Transformation.iterate L (localGroupStart C + k.1) x.1 := hVal.symm
    _ = (ambientResiduePower hL C k).1 x.1 := rfl
    _ = K.1 x.1 := by rw [hK]

/-- Multiplication in the ambient carrier, with the same chronological
composition convention as the represented local group. -/
noncomputable def ambientPowerComp
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (after before : CanonicalAmbientPowerCarrier hL C) :
    CanonicalAmbientPowerCarrier hL C :=
  ⟨Transformation.comp after.1 before.1,
    (canonicalPowerLocalGroup hL C).comp_carrier before.2 after.2⟩

/-- Identity in the exact ambient power carrier. -/
noncomputable def ambientPowerUnit
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    CanonicalAmbientPowerCarrier hL C :=
  ⟨(canonicalPowerLocalGroup hL C).unit,
    (canonicalPowerLocalGroup hL C).unit_carrier⟩

/-- Inversion in the exact ambient power carrier. -/
noncomputable def ambientPowerInverse
    {α : Type u}
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (K : CanonicalAmbientPowerCarrier hL C) :
    CanonicalAmbientPowerCarrier hL C :=
  ⟨(canonicalPowerLocalGroup hL C).inverse K.1,
    (canonicalPowerLocalGroup hL C).inverse_carrier K.2⟩

/-- The ambient/eventual equivalence preserves multiplication. -/
theorem ambientPowerEquivEventualCyclic_comp
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (after before : CanonicalAmbientPowerCarrier hL C) :
    ambientPowerEquivEventualCyclic hL C
        (ambientPowerComp hL C after before) =
      ambientPowerEquivEventualCyclic hL C after *
        ambientPowerEquivEventualCyclic hL C before := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  calc
    ((ambientPowerEquivEventualCyclic hL C
        (ambientPowerComp hL C after before)).1 x).1 =
      (ambientPowerComp hL C after before).1 x.1 :=
        ambientPowerEquivEventualCyclic_restricts hL C _ x
    _ = after.1 (before.1 x.1) := rfl
    _ = after.1
        ((ambientPowerEquivEventualCyclic hL C before).1 x).1 := by
      rw [ambientPowerEquivEventualCyclic_restricts]
    _ = ((ambientPowerEquivEventualCyclic hL C after).1
        ((ambientPowerEquivEventualCyclic hL C before).1 x)).1 :=
      (ambientPowerEquivEventualCyclic_restricts hL C _ _).symm
    _ = (((ambientPowerEquivEventualCyclic hL C after *
        ambientPowerEquivEventualCyclic hL C before :
          CanonicalCyclicLocalGroup C).1) x).1 := rfl

/-- The ambient/eventual equivalence preserves the local identity. -/
theorem ambientPowerEquivEventualCyclic_unit
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    ambientPowerEquivEventualCyclic hL C (ambientPowerUnit hL C) = 1 := by
  let E := ambientPowerEquivEventualCyclic hL C (ambientPowerUnit hL C)
  have hUnitComp :
      ambientPowerComp hL C (ambientPowerUnit hL C) (ambientPowerUnit hL C) =
        ambientPowerUnit hL C := by
    apply Subtype.ext
    exact (canonicalPowerLocalGroup hL C).unit_left
      (canonicalPowerLocalGroup hL C).unit_carrier
  have hIdempotent : E * E = E := by
    rw [← ambientPowerEquivEventualCyclic_comp, hUnitComp]
  apply mul_left_cancel (a := E)
  rw [hIdempotent, mul_one]

/-- The ambient/eventual equivalence preserves inversion. -/
theorem ambientPowerEquivEventualCyclic_inverse
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (K : CanonicalAmbientPowerCarrier hL C) :
    ambientPowerEquivEventualCyclic hL C (ambientPowerInverse hL C K) =
      (ambientPowerEquivEventualCyclic hL C K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ambientPowerEquivEventualCyclic_comp]
  have hInverse :
      ambientPowerComp hL C (ambientPowerInverse hL C K) K =
        ambientPowerUnit hL C := by
    apply Subtype.ext
    exact (canonicalPowerLocalGroup hL C).inverse_left K.2
  rw [hInverse, ambientPowerEquivEventualCyclic_unit]

/-- The exact ambient carrier is nontrivial exactly when the canonical period
is above one. -/
theorem canonicalAmbientPowerCarrier_nontrivial_iff
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    Nontrivial (CanonicalAmbientPowerCarrier hL C) ↔ 1 < C.period := by
  classical
  letI : Fintype (CanonicalAmbientPowerCarrier hL C) :=
    Fintype.ofEquiv (Fin C.period) (ambientResidueEquiv hL C)
  rw [← Finite.one_lt_card_iff_nontrivial,
    canonicalAmbientPowerCarrier_card]

/-- Proof-bearing ambient cyclic power group attached to a canonical finite
height-period certificate.  The exact carrier is parametrized by residues and
the group laws are the laws of the represented ambient transformations. -/
structure AmbientCyclicPowerGroupData
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) where
  start : Nat
  start_eq : start = localGroupStart C
  height_le_start : C.height ≤ start
  period_dvd_start : C.period ∣ start
  start_le : ∀ e, C.height ≤ e → C.period ∣ e → start ≤ e
  group : LocalGroupWitness S
  group_eq : group = canonicalPowerLocalGroup hL C
  unit_eq : group.unit = Transformation.iterate L start
  carrier_iff_residue : ∀ K,
    group.Carrier K ↔
      ∃ k : Fin C.period,
        K = Transformation.iterate L (start + k.1)
  admitted : ∀ K, group.Carrier K → S.Mem K
  closed : ∀ {before after}, group.Carrier before → group.Carrier after →
    group.Carrier (Transformation.comp after before)
  associative : ∀ (a b c : Transformation α),
    Transformation.comp a (Transformation.comp b c) =
      Transformation.comp (Transformation.comp a b) c
  unit_left : ∀ {K}, group.Carrier K →
    Transformation.comp group.unit K = K
  unit_right : ∀ {K}, group.Carrier K →
    Transformation.comp K group.unit = K
  inverse_left : ∀ {K}, group.Carrier K →
    Transformation.comp (group.inverse K) K = group.unit
  inverse_right : ∀ {K}, group.Carrier K →
    Transformation.comp K (group.inverse K) = group.unit
  residueEquiv : Fin C.period ≃ CanonicalAmbientPowerCarrier hL C
  finiteCarrier : Nonempty (Fintype (CanonicalAmbientPowerCarrier hL C))
  cardinality : Nat.card (CanonicalAmbientPowerCarrier hL C) = C.period
  generated : Function.Surjective (ambientResiduePower hL C)
  eventualEquiv :
    CanonicalAmbientPowerCarrier hL C ≃ CanonicalCyclicLocalGroup C
  eventualEquiv_restricts : ∀ K x,
    ((eventualEquiv K).1 x).1 = K.1 x.1
  eventualEquiv_comp : ∀ after before,
    eventualEquiv (ambientPowerComp hL C after before) =
      eventualEquiv after * eventualEquiv before
  eventualEquiv_unit : eventualEquiv (ambientPowerUnit hL C) = 1
  eventualEquiv_inverse : ∀ K,
    eventualEquiv (ambientPowerInverse hL C K) = (eventualEquiv K)⁻¹
  nontrivial_iff :
    Nontrivial (CanonicalAmbientPowerCarrier hL C) ↔ 1 < C.period

/-- Construct the complete ambient cyclic power group from the canonical
height-period certificate and admitted membership of its generator. -/
noncomputable def ambientCyclicPowerGroupData
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L) :
    AmbientCyclicPowerGroupData hL C := by
  classical
  let G := canonicalPowerLocalGroup hL C
  exact {
    start := localGroupStart C
    start_eq := rfl
    height_le_start := height_le_localGroupStart C
    period_dvd_start := period_dvd_localGroupStart C
    start_le := fun e => localGroupStart_le_of_height_le_of_period_dvd C
    group := G
    group_eq := rfl
    unit_eq := rfl
    carrier_iff_residue := by
      intro K
      constructor
      · intro hK
        rcases ambientResiduePower_surjective hL C ⟨K, hK⟩ with ⟨k, hk⟩
        exact ⟨k, congrArg Subtype.val hk |>.symm⟩
      · rintro ⟨k, rfl⟩
        exact (ambientResiduePower hL C k).2
    admitted := G.carrier_mem
    closed := G.comp_carrier
    associative := Transformation.comp_assoc
    unit_left := G.unit_left
    unit_right := G.unit_right
    inverse_left := G.inverse_left
    inverse_right := G.inverse_right
    residueEquiv := ambientResidueEquiv hL C
    finiteCarrier := ⟨Fintype.ofEquiv (Fin C.period) (ambientResidueEquiv hL C)⟩
    cardinality := canonicalAmbientPowerCarrier_card hL C
    generated := ambientResiduePower_surjective hL C
    eventualEquiv := ambientPowerEquivEventualCyclic hL C
    eventualEquiv_restricts := ambientPowerEquivEventualCyclic_restricts hL C
    eventualEquiv_comp := ambientPowerEquivEventualCyclic_comp hL C
    eventualEquiv_unit := ambientPowerEquivEventualCyclic_unit hL C
    eventualEquiv_inverse := ambientPowerEquivEventualCyclic_inverse hL C
    nontrivial_iff := canonicalAmbientPowerCarrier_nontrivial_iff hL C
  }

/-- MM-T3 with the ambient monogenic transformation-group data, using the
full transformation monoid only as the canonical admission context. -/
structure HeightPeriodAmbientGroupConclusion
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) where
  normalForm : HeightPeriodNormalFormConclusion L
  ambient : AmbientCyclicPowerGroupData
    (S := TransformationMonoid.full α) (by trivial :
      (TransformationMonoid.full α).Mem L) normalForm.certificate

/-- Complete proof-bearing MM-T3 endpoint, including the ambient residue
group and its equivalence with the eventual-image cyclic subgroup. -/
noncomputable def MM_T3_height_period_and_ambient_cyclic_group
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) : HeightPeriodAmbientGroupConclusion L := by
  let N := MM_T3_height_period_normal_form L
  exact {
    normalForm := N
    ambient := ambientCyclicPowerGroupData
      (S := TransformationMonoid.full α) (by trivial) N.certificate
  }

/-- Period above one supplies a nontrivial ambient cyclic local group. -/
theorem canonicalPowerLocalGroup_nontrivial
    {α : Type u}
    [Finite α]
    {S : TransformationMonoid α}
    {L : Transformation α}
    (hL : S.Mem L)
    (C : HeightPeriodCertificate L)
    (hPeriod : 1 < C.period) :
    (canonicalPowerLocalGroup hL C).Nontrivial := by
  let start := localGroupStart C
  refine ⟨Transformation.iterate L (start + 1), ⟨1, rfl⟩, ?_⟩
  intro hEq
  change Transformation.iterate L (start + 1) =
    Transformation.iterate L start at hEq
  have hPower := eventualPermutation_pow_eq_of_iterate_eq C hEq
  have hGenerator : eventualPermutation C = 1 := by
    apply mul_left_cancel (a := (eventualPermutation C) ^ start)
    calc
      (eventualPermutation C) ^ start * eventualPermutation C =
          (eventualPermutation C) ^ (start + 1) := (pow_succ _ _).symm
      _ = (eventualPermutation C) ^ start := hPower
      _ = (eventualPermutation C) ^ start * 1 := (mul_one _).symm
  have hOrder : orderOf (eventualPermutation C) = 1 := by simp [hGenerator]
  rw [eventualPermutation_orderOf C] at hOrder
  omega

/-- Every element in an ambient local group has nontrivial canonical period
unless it is the local identity. -/
theorem localGroup_element_period_gt_one
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (G : LocalGroupWitness S)
    {L : Transformation α}
    (hL : G.Carrier L)
    (hNe : L ≠ G.unit) :
    1 < (finiteHeightPeriodCertificate L).period := by
  let C := finiteHeightPeriodCertificate L
  have hNotOne : C.period ≠ 1 := by
    intro hOne
    have hRec : Transformation.iterate L (C.height + 1) =
        Transformation.iterate L C.height := by
      simpa [hOne] using C.recurrence
    by_cases hHeight : C.height = 0
    · apply hNe
      have hIdentity : L = Transformation.identity := by
        rw [hHeight] at hRec
        simpa [Transformation.iterate] using hRec
      calc
        L = Transformation.comp G.unit L := (G.unit_left hL).symm
        _ = G.unit := by simp [hIdentity]
    · apply hNe
      let a := Transformation.iterate L C.height
      have ha : G.Carrier a := G.iterate_carrier hL (Nat.pos_of_ne_zero hHeight)
      apply G.cancel_after ha hL G.unit_carrier
      calc
        Transformation.comp a L =
            Transformation.iterate L (C.height + 1) := by
              exact (Transformation.iterate_succ L C.height).symm
        _ = Transformation.iterate L C.height := hRec
        _ = Transformation.comp a G.unit := (G.unit_right ha).symm
  change 1 < C.period
  have hPos := C.period_pos
  omega

/-- Periodic elements are exactly the elements supplying nontrivial local
groups. -/
theorem hasPeriodicElement_iff_hasNontrivialLocalGroup
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) :
    HasPeriodicElement S ↔ HasNontrivialLocalGroup S := by
  constructor
  · rintro ⟨L, hL, C, hPeriod⟩
    exact ⟨canonicalPowerLocalGroup hL C,
      canonicalPowerLocalGroup_nontrivial hL C hPeriod⟩
  · rintro ⟨G, L, hL, hNe⟩
    let C := finiteHeightPeriodCertificate L
    exact ⟨L, G.carrier_mem L hL, C,
      localGroup_element_period_gt_one G hL hNe⟩

/-- Positive powers of a minimum-rank element remain at minimum rank. -/
theorem minimumRankElement_iterate_pos
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    {L : Transformation α}
    (hL : MinimumRankElement D L)
    {n : Nat}
    (hn : 0 < n) :
    MinimumRankElement D (Transformation.iterate L n) := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simpa [Transformation.iterate]
      | succ n =>
          rw [Transformation.iterate_succ]
          exact minimumRankElement_comp_right D (ih (by omega)) hL.1

/-- Powers beginning at the least period multiple above the height remain at
minimum rank, including the only delicate case `height = start = exponent =
0`, where the positive period power proves that the ambient identity also has
minimum rank. -/
theorem minimumRankElement_iterate_localGroupStart_add
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    {L : Transformation α}
    (hL : MinimumRankElement D L)
    (C : HeightPeriodCertificate L)
    (n : Nat) :
    MinimumRankElement D
      (Transformation.iterate L (localGroupStart C + n)) := by
  by_cases hPositive : 0 < localGroupStart C + n
  · exact minimumRankElement_iterate_pos D hL hPositive
  · have hExponent : localGroupStart C + n = 0 := by omega
    have hStart : localGroupStart C = 0 := by omega
    have hHeight : C.height = 0 := by
      have := height_le_localGroupStart C
      omega
    have hPeriodMinimum :=
      minimumRankElement_iterate_pos D hL C.period_pos
    have hRecurrence := C.recurrence
    unfold RecursAt at hRecurrence
    have hPeriodPower :
        Transformation.iterate L C.period = Transformation.identity := by
      simpa [hHeight] using hRecurrence
    rw [hPeriodPower] at hPeriodMinimum
    simpa [hExponent] using hPeriodMinimum

/-- The canonical power local group of a minimum-rank periodic element lies
entirely in the minimum-rank ideal. -/
theorem canonicalPowerLocalGroup_atMinimumRank
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    {L : Transformation α}
    (hL : MinimumRankElement D L)
    (C : HeightPeriodCertificate L) :
    (canonicalPowerLocalGroup hL.1 C).AtMinimumRank (D := D) := by
  intro K hK
  rcases hK with ⟨n, rfl⟩
  exact minimumRankElement_iterate_localGroupStart_add D hL C n

/-- Kernel groups are exactly minimum-rank periodic elements. -/
theorem hasKernelGroup_iff_hasMinimumRankPeriodicElement
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) :
    HasKernelGroup D ↔ HasMinimumRankPeriodicElement D := by
  constructor
  · rintro ⟨G, ⟨L, hL, hNe⟩, hMinimum⟩
    let C := finiteHeightPeriodCertificate L
    exact ⟨L, hMinimum L hL, C,
      localGroup_element_period_gt_one G hL hNe⟩
  · rintro ⟨L, hMinimum, C, hPeriod⟩
    exact ⟨canonicalPowerLocalGroup hMinimum.1 C,
      canonicalPowerLocalGroup_nontrivial hMinimum.1 C hPeriod,
      canonicalPowerLocalGroup_atMinimumRank D hMinimum C⟩

/-- Two transformations are H-related when they have exactly the same image
and kernel relation. -/
structure TransformationHRelated
    {α : Type u}
    (L K : Transformation α) : Prop where
  image_iff : ∀ y, (∃ x, L x = y) ↔ ∃ x, K x = y
  kernel_iff : ∀ x y, L x = L y ↔ K x = K y

/-- Every element of a represented local group is H-related to its local
identity.  This is derived from the unit and inverse laws. -/
theorem localGroup_carrier_hRelated_unit
    {α : Type u}
    {S : TransformationMonoid α}
    (G : LocalGroupWitness S)
    {L : Transformation α}
    (hL : G.Carrier L) :
    TransformationHRelated L G.unit := by
  constructor
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨L x, congrFun (G.unit_left hL) x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨G.inverse L x, congrFun (G.inverse_right hL) x⟩
  · intro x y
    constructor
    · intro hEq
      have := congrArg (G.inverse L) hEq
      simpa only [← Transformation.comp_apply, G.inverse_left hL] using this
    · intro hEq
      have := congrArg L hEq
      simpa only [← Transformation.comp_apply, G.unit_right hL] using this

/-- Proof-bearing cyclic H-class data constructed from a minimum-rank periodic
element.  The group is the canonical positive-power group of the displayed
element, rather than an assumed kernel-group witness. -/
structure KernelHClassGroupData
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) where
  element : Transformation α
  minimum : MinimumRankElement D element
  certificate : HeightPeriodCertificate element
  period_gt_one : 1 < certificate.period
  ambient : AmbientCyclicPowerGroupData minimum.1 certificate
  ambient_cardinality :
    Nat.card (CanonicalAmbientPowerCarrier minimum.1 certificate) =
      certificate.period
  cyclic_nontrivial :
    (canonicalPowerLocalGroup minimum.1 certificate).Nontrivial
  cyclic_atMinimumRank :
    (canonicalPowerLocalGroup minimum.1 certificate).AtMinimumRank (D := D)
  hClass : ∀ L,
    (canonicalPowerLocalGroup minimum.1 certificate).Carrier L →
    TransformationHRelated L
      (canonicalPowerLocalGroup minimum.1 certificate).unit

/-- Kernel-group existence is equivalent to proof-bearing minimum-rank
periodic H-class data.  The forward direction first extracts the periodic
element and then constructs its canonical cyclic local group; the reverse
direction uses that constructed group. -/
theorem hasKernelGroup_iff_kernelHClassGroupData
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) :
    HasKernelGroup D ↔ Nonempty (KernelHClassGroupData D) := by
  constructor
  · intro hKernel
    rcases (hasKernelGroup_iff_hasMinimumRankPeriodicElement D).mp hKernel with
      ⟨L, hMinimum, C, hPeriod⟩
    exact ⟨{
      element := L
      minimum := hMinimum
      certificate := C
      period_gt_one := hPeriod
      ambient := ambientCyclicPowerGroupData hMinimum.1 C
      ambient_cardinality := canonicalAmbientPowerCarrier_card hMinimum.1 C
      cyclic_nontrivial := canonicalPowerLocalGroup_nontrivial hMinimum.1 C hPeriod
      cyclic_atMinimumRank := canonicalPowerLocalGroup_atMinimumRank D hMinimum C
      hClass := fun K hK =>
        localGroup_carrier_hRelated_unit
          (canonicalPowerLocalGroup hMinimum.1 C) hK
    }⟩
  · rintro ⟨H⟩
    exact ⟨canonicalPowerLocalGroup H.minimum.1 H.certificate,
      H.cyclic_nontrivial, H.cyclic_atMinimumRank⟩

/-- Complete MM-T5 conclusion panel. -/
structure MinimumRankLocalGroupConclusion
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) where
  ideal : MinimumRankIdealCertificate D
  ambient_power_group : ∀ {L : Transformation α} (hL : S.Mem L)
    (C : HeightPeriodCertificate L), AmbientCyclicPowerGroupData hL C
  periodic_iff_cyclic_local_group :
    HasPeriodicElement S ↔ HasNontrivialLocalGroup S
  kernel_iff_minimum_rank_periodic :
    HasKernelGroup D ↔ HasMinimumRankPeriodicElement D
  kernel_iff_hClass_data :
    HasKernelGroup D ↔ Nonempty (KernelHClassGroupData D)

/-- Unconditional finite-monoid MM-T5 result: the minimum-rank witness is
constructed canonically before the ideal/local-group theorem panel is built. -/
structure MinimumRankLocalGroupExistenceConclusion
    { α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) where
  minimumRankData : MinimumRankData S
  conclusion : MinimumRankLocalGroupConclusion minimumRankData

/-- Build the complete MM-T5 panel from an explicitly supplied minimum-rank
certificate.  The release endpoint below constructs this certificate for every
finite transformation monoid. -/
noncomputable def minimumRankLocalGroupConclusion
    { α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) :
    MinimumRankLocalGroupConclusion D where
  ideal := minimumRankIdealCertificate D
  ambient_power_group := by
    intro L hL C
    exact ambientCyclicPowerGroupData hL C
  periodic_iff_cyclic_local_group :=
    hasPeriodicElement_iff_hasNontrivialLocalGroup S
  kernel_iff_minimum_rank_periodic :=
    hasKernelGroup_iff_hasMinimumRankPeriodicElement D
  kernel_iff_hClass_data :=
    hasKernelGroup_iff_kernelHClassGroupData D

/-- MM-T5: minimum-rank elements form a nonempty two-sided ideal; every
periodic element constructs an ambient cyclic power local group and every
nontrivial local group yields a periodic element; kernel groups are exactly
the minimum-rank periodic instances and carry derived cyclic H-class data.
The finite minimum-rank datum is part of the construction, not a premise. -/
noncomputable def MM_T5_minimum_rank_ideal_and_local_groups
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) :
    MinimumRankLocalGroupExistenceConclusion S := by
  let D := finiteMinimumRankData S
  exact {
    minimumRankData := D
    conclusion := minimumRankLocalGroupConclusion D
  }

end MemoryMonoid
