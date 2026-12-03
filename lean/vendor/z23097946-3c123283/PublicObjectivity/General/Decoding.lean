import PublicObjectivity.General.Faults
import PublicObjectivity.Witnesses.Codes

namespace PublicObjectivity.General

universe u v w x y z

/-- D4-T2.1: D4's corruption relation is exactly the Hamming-distance
ball of the declared radius. -/
theorem corruption_iff_hamming_le {G : Type y} [Fintype G]
    [DecidableEq G] {Code : G → Type z}
    [∀ g, DecidableEq (Code g)]
    (original report : (g : G) → Code g) (b : ℕ) :
    Corruption b original report ↔ hammingDist original report ≤ b := by
  classical
  constructor
  · rintro ⟨failed, hcard, hagree⟩
    change (Finset.univ.filter (fun g : G =>
      original g ≠ report g)).card ≤ b
    have hsub : (Finset.univ.filter (fun g : G =>
        original g ≠ report g)) ⊆ failed := by
      intro g hg
      by_contra hnot
      exact (Finset.mem_filter.mp hg).2 (hagree g hnot).symm
    exact (Finset.card_le_card hsub).trans hcard
  · intro h
    change (Finset.univ.filter (fun g : G =>
      original g ≠ report g)).card ≤ b at h
    refine ⟨Finset.univ.filter (fun g : G => original g ≠ report g), h, ?_⟩
    intro g hg
    by_contra hne
    exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩)

/-- At distance at most `2b`, two dependent-product codewords have one
common report within `b` corruptions of each. -/
private theorem common_corrupted_report {G : Type y} [Fintype G]
    [DecidableEq G] {Code : G → Type z}
    [∀ g, DecidableEq (Code g)]
    (x y : (g : G) → Code g) (b : ℕ)
    (hxy : hammingDist x y ≤ 2 * b) :
    ∃ r : (g : G) → Code g,
      Corruption b x r ∧ Corruption b y r := by
  classical
  let D : Finset G := Finset.univ.filter (fun g => x g ≠ y g)
  have hD : D.card ≤ 2 * b := by simpa [D, hammingDist] using hxy
  by_cases hsmall : D.card ≤ b
  · refine ⟨x, ?_, ?_⟩
    · refine ⟨∅, by simp, ?_⟩
      intro g hg
      rfl
    · refine ⟨D, hsmall, ?_⟩
      intro g hg
      have heq : x g = y g := by
        by_contra hne
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact heq
  · have hb : b ≤ D.card := by omega
    obtain ⟨A, hAD, hAcard⟩ := Finset.exists_subset_card_eq hb
    let r : (g : G) → Code g := fun g => if g ∈ A then x g else y g
    have hrest : (D \ A).card ≤ b := by
      rw [Finset.card_sdiff_of_subset hAD]
      omega
    refine ⟨r, ?_, ?_⟩
    · refine ⟨D \ A, hrest, ?_⟩
      intro g hg
      by_cases hga : g ∈ A
      · simp [r, hga]
      · have hgD : g ∉ D := by
          intro hmem
          exact hg (Finset.mem_sdiff.mpr ⟨hmem, hga⟩)
        have heq : x g = y g := by
          by_contra hne
          exact hgD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [r, hga, heq]
    · refine ⟨A, by omega, ?_⟩
      intro g hg
      simp [r, hg]

/-- D4-T2.1: one report within `b` corruptions of two codewords can carry
only one target value exactly at the `2b+1` target-distance threshold. -/
theorem T2_1_pairwise_uniqueness_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    (∀ (r : (γ : G) → Transcript F group γ) (a c : W),
      Corruption b (codeword F group a) r →
      Corruption b (codeword F group c) r → p a = p c) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p := by
  classical
  constructor
  · intro hunique
    apply (T1_2_le_targetDistance_iff F group p _).mpr
    intro a c hac
    by_contra hnot
    have hnat : groupDistance F group a c ≤ 2 * b := by
      have hlt : (groupDistance F group a c : ℕ∞) < (2 * b + 1 : ℕ∞) :=
        lt_of_not_ge hnot
      have hltNat : groupDistance F group a c < 2 * b + 1 := by
        exact_mod_cast hlt
      omega
    obtain ⟨r, ha, hc⟩ := common_corrupted_report
      (codeword F group a) (codeword F group c) b (by
        simpa only [groupDistance] using hnat)
    exact hac (hunique r a c ha hc)
  · intro hdist r a c ha hc
    by_contra hac
    have hmin := (T1_2_le_targetDistance_iff F group p _).mp hdist a c hac
    have hminNat : 2 * b + 1 ≤ groupDistance F group a c := by
      exact_mod_cast hmin
    have htri := hammingDist_triangle
      (codeword F group a) r (codeword F group c)
    have ha' := (corruption_iff_hamming_le _ _ b).mp ha
    have hc' := (corruption_iff_hamming_le _ _ b).mp hc
    rw [hammingDist_comm r] at htri
    have heq : groupDistance F group a c =
        hammingDist (codeword F group a) (codeword F group c) := rfl
    rw [heq] at hminNat
    omega

/-- D4-T2.1: a single decoder for every bounded corruption report exists
exactly at the target-relative `2b+1` threshold. The default value outside
the admissible report set comes from D4's nonempty admitted world carrier. -/
theorem T2_1_corruption_decoder_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    (∃ dec : ((γ : G) → Transcript F group γ) → T,
      ∀ (a : W) (r : (γ : G) → Transcript F group γ),
        Corruption b (codeword F group a) r → dec r = p a) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p := by
  classical
  rw [← T2_1_pairwise_uniqueness_iff]
  constructor
  · rintro ⟨dec, hdec⟩ r a c ha hc
    exact (hdec a r ha).symm.trans (hdec c r hc)
  · intro hunique
    let w0 : W := Classical.choice D.inhabitedWorlds
    let dec : ((γ : G) → Transcript F group γ) → T :=
      fun r => if h : ∃ a : W, Corruption b (codeword F group a) r
        then p (Classical.choose h) else p w0
    refine ⟨dec, ?_⟩
    intro a r ha
    have hex : ∃ c : W, Corruption b (codeword F group c) r := ⟨a, ha⟩
    change (if h : ∃ c : W, Corruption b (codeword F group c) r
      then p (Classical.choose h) else p w0) = p a
    rw [dif_pos hex]
    exact hunique r _ a (Classical.choose_spec hex) ha

end PublicObjectivity.General

namespace PublicObjectivity.General

universe u v w x y

/-- Two erased dependent-product reports agree exactly when their worlds
have the same readings on every surviving public test. -/
theorem erasure_report_eq_iff_kernel {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {scope : FailureScope G} (E : Erasure scope) (a c : W) :
    E.report (codeword F group a) = E.report (codeword F group c) ↔
      publicKernel (surviving F group E.failed) a c := by
  classical
  constructor
  · intro heq t ht
    have hsurv := Finset.mem_filter.mp ht
    have hgroup := congrFun heq (group t)
    have htrans : codeword F group a (group t) =
        codeword F group c (group t) := by
      simpa [Erasure.report, hsurv.2] using hgroup
    have hvalue : D.measurand t a = D.measurand t c := by
      simpa only [codeword] using congrFun htrans
        (⟨t, hsurv.1, rfl⟩ :
          {s : Test // s ∈ F.tests ∧ group s = group t})
    exact hvalue
  · intro hker
    funext γ
    by_cases hfailed : γ ∈ E.failed
    · simp [Erasure.report, hfailed]
    · simp only [Erasure.report, if_neg hfailed, Option.some.injEq]
      funext t
      have ht : t.1 ∈ (surviving F group E.failed).tests := by
        apply Finset.mem_filter.mpr
        refine ⟨t.2.1, ?_⟩
        simpa [t.2.2] using hfailed
      exact hker t.1 ht

/-- D4-T2.2: a decoder receives both the known allowed erasure and its
dependent-product report. -/
def ErasureDecodable {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) : Prop :=
  ∃ dec : (E : Erasure scope) →
      ((γ : G) → Option (Transcript F group γ)) → T,
    ∀ (E : Erasure scope) (a : W),
      dec E (E.report (codeword F group a)) = p a

/-- D4-T2.2: decoding every allowed known erasure is equivalent to robust
identifiability through the surviving public tests. -/
theorem T2_2_erasure_decoder_iff_robust {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) :
    ErasureDecodable F group p scope ↔
      RobustIdentifiable F group p scope := by
  classical
  constructor
  · rintro ⟨dec, hdec⟩ Φ hΦ a c hker
    let E : Erasure scope := ⟨Φ, hΦ⟩
    have heq : E.report (codeword F group a) =
        E.report (codeword F group c) :=
      (erasure_report_eq_iff_kernel F group E a c).mpr hker
    exact (hdec E a).symm.trans (heq ▸ hdec E c)
  · intro hrobust
    let w0 : W := Classical.choice D.inhabitedWorlds
    let dec : (E : Erasure scope) →
        ((γ : G) → Option (Transcript F group γ)) → T :=
      fun E r => if h : ∃ a : W, E.report (codeword F group a) = r
        then p (Classical.choose h) else p w0
    refine ⟨dec, ?_⟩
    intro E a
    have hex : ∃ c : W, E.report (codeword F group c) =
        E.report (codeword F group a) := ⟨a, rfl⟩
    change (if h : ∃ c : W, E.report (codeword F group c) =
      E.report (codeword F group a) then p (Classical.choose h) else p w0) = p a
    rw [dif_pos hex]
    exact hrobust E.failed E.allowed _ a
      ((erasure_report_eq_iff_kernel F group E _ a).mp
        (Classical.choose_spec hex))

/-- D4-T2.2: at cardinal failure level `b`, a known-erasure decoder
exists exactly when D4 target distance is at least `b+1`. -/
theorem T2_2_erasure_decoder_iff_distance {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    ErasureDecodable F group p (cardinalScope G b) ↔
      (b + 1 : ℕ∞) ≤ targetDistance F group p := by
  exact (T2_2_erasure_decoder_iff_robust F group p _).trans
    (T1_2_robust_iff_targetDistance F group p b)

/-- D4-T2.3: between the two target-distance thresholds, known erasures
decode at level `b` and unknown corruptions do not. -/
theorem T2_3_erasure_without_corruption {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ)
    (hlow : (b + 1 : ℕ∞) ≤ targetDistance F group p)
    (hhigh : targetDistance F group p < (2 * b + 1 : ℕ∞)) :
    ErasureDecodable F group p (cardinalScope G b) ∧
      ¬ (∃ dec : ((γ : G) → Transcript F group γ) → T,
        ∀ (a : W) (r : (γ : G) → Transcript F group γ),
          Corruption b (codeword F group a) r → dec r = p a) := by
  constructor
  · exact (T2_2_erasure_decoder_iff_distance F group p b).mpr hlow
  · intro hdec
    have hbound := (T2_1_corruption_decoder_iff F group p b).mp hdec
    exact (not_le_of_gt hhigh) hbound

/-- W-D4-2 instantiates T2.3 at `b = 2`: distance three tolerates two
known erasures but cannot correct two unknown corruptions. -/
theorem T2_3_triple_instance :
    ErasureDecodable Witnesses.displaySet Witnesses.independentGroup
      (id : Bool → Bool) (cardinalScope (Fin 3) 2) ∧
      ¬ (∃ dec : ((γ : Fin 3) →
          Transcript Witnesses.displaySet Witnesses.independentGroup γ) → Bool,
        ∀ (a : Bool) (r : (γ : Fin 3) →
            Transcript Witnesses.displaySet Witnesses.independentGroup γ),
          Corruption 2 (codeword Witnesses.displaySet
            Witnesses.independentGroup a) r → dec r = a) := by
  apply T2_3_erasure_without_corruption Witnesses.displaySet
    Witnesses.independentGroup (id : Bool → Bool) 2
  · rw [Witnesses.W_D4_2_D4_target_distances.1]
    norm_num
  · rw [Witnesses.W_D4_2_D4_target_distances.1]
    norm_num

end PublicObjectivity.General
