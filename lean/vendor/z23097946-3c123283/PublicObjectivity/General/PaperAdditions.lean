import PublicObjectivity.General.Decoding
import PublicObjectivity.General.Transport
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace PublicObjectivity.General

universe u v w x y z

/-- D4-D5 with a general declared failure scope: outside one allowed group
set, the corrupted report agrees with the original. -/
def ScopedCorruption {G : Type y} [DecidableEq G] (scope : FailureScope G)
    {Code : G → Type z} (original report : (g : G) → Code g) : Prop :=
  ∃ failed : Finset G, scope.allowed failed ∧ ∀ g ∉ failed, report g = original g

/-- The cardinal-scope specialization is exactly the frozen D4 corruption relation. -/
theorem scopedCorruption_cardinal_iff {G : Type y} [DecidableEq G]
    {Code : G → Type z} (original report : (g : G) → Code g) (b : ℕ) :
    ScopedCorruption (cardinalScope G b) original report ↔ Corruption b original report :=
  Iff.rfl

section Tests

variable {W : Type u} {I : Type v} {U : I → Type w} {Test : Type x}
  [DecidableEq Test] {D : LawfulTests W I U Test}

/-- A separating group is exactly a differing coordinate of D4's dependent codeword. -/
theorem codeword_coord_ne_iff_GSep {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) (γ : G) :
    codeword F group a γ ≠ codeword F group b γ ↔ γ ∈ GSep F group a b := by
  classical
  constructor
  · intro h
    by_contra hnot
    apply h
    funext t
    by_contra hne
    have ht : t.1 ∈ TSep F a b := Finset.mem_filter.mpr ⟨t.2.1, hne⟩
    exact hnot (Finset.mem_image.mpr ⟨t.1, ht, t.2.2⟩)
  · intro hγ heq
    obtain ⟨t, ht, htg⟩ := Finset.mem_image.mp hγ
    have hvalue : D.measurand t a = D.measurand t b := by
      simpa only [codeword] using congrFun heq
        (⟨t, (Finset.mem_filter.mp ht).1, htg⟩ :
          {s : Test // s ∈ F.tests ∧ group s = γ})
    exact (Finset.mem_filter.mp ht).2 hvalue

/-- Two codewords admit a common report with specified corruption sets iff
their separating groups are covered by the union of those sets. -/
theorem common_scoped_report_iff {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) (Φ Ψ : Finset G) :
    (∃ r : (γ : G) → Transcript F group γ,
      (∀ γ ∉ Φ, r γ = codeword F group a γ) ∧
      (∀ γ ∉ Ψ, r γ = codeword F group b γ)) ↔ GSep F group a b ⊆ Φ ∪ Ψ := by
  classical
  constructor
  · rintro ⟨r, ha, hb⟩ γ hγ
    by_cases hΦ : γ ∈ Φ
    · exact Finset.mem_union_left _ hΦ
    by_cases hΨ : γ ∈ Ψ
    · exact Finset.mem_union_right _ hΨ
    exact ((codeword_coord_ne_iff_GSep F group a b γ).mpr hγ
      ((ha γ hΦ).symm.trans (hb γ hΨ))).elim
  · intro hsub
    let r : (γ : G) → Transcript F group γ :=
      fun γ => if γ ∈ Φ then codeword F group b γ else codeword F group a γ
    refine ⟨r, ?_, ?_⟩
    · intro γ hγ
      simp [r, hγ]
    · intro γ hΨ
      by_cases hΦ : γ ∈ Φ
      · simp [r, hΦ]
      · have heq : codeword F group a γ = codeword F group b γ := by
          by_contra hne
          have hγ := hsub ((codeword_coord_ne_iff_GSep F group a b γ).mp hne)
          rcases Finset.mem_union.mp hγ with hγ | hγ
          · exact hΦ hγ
          · exact hΨ hγ
        simp [r, hΦ, heq]

/-- A single decoder must handle all reports licensed by the declared failure scope. -/
def ScopedCorruptionDecodable {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type z} (p : W → T)
    (scope : FailureScope G) : Prop :=
  ∃ dec : ((γ : G) → Transcript F group γ) → T,
    ∀ a r, ScopedCorruption scope (codeword F group a) r → dec r = p a

/-- General corruption pairwise uniqueness: two independently allowed corruption
sets may not jointly hide a target-different pair. No finiteness of `G` is needed. -/
theorem scoped_corruption_pairwise_iff {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type z} (p : W → T)
    (scope : FailureScope G) :
    (∀ (r : (γ : G) → Transcript F group γ) (a b : W),
      ScopedCorruption scope (codeword F group a) r →
      ScopedCorruption scope (codeword F group b) r → p a = p b) ↔
    (∀ a b : W, p a ≠ p b → ∀ Φ Ψ : Finset G,
      scope.allowed Φ → scope.allowed Ψ → ¬ GSep F group a b ⊆ Φ ∪ Ψ) := by
  classical
  constructor
  · intro hunique a b hp Φ Ψ hΦ hΨ hsub
    obtain ⟨r, ha, hb⟩ := (common_scoped_report_iff F group a b Φ Ψ).mpr hsub
    exact hp (hunique r a b ⟨Φ, hΦ, ha⟩ ⟨Ψ, hΨ, hb⟩)
  · intro h r a b ha hb
    obtain ⟨Φ, hΦ, ha⟩ := ha
    obtain ⟨Ψ, hΨ, hb⟩ := hb
    by_contra hp
    exact h a b hp Φ Ψ hΦ hΨ ((common_scoped_report_iff F group a b Φ Ψ).mp ⟨r, ha, hb⟩)

/-- Verified XIV: the general corruption decoder criterion, including empty and
non-downward-closed failure scopes. The lawful world carrier supplies the default. -/
theorem scoped_corruption_decoder_iff {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type z} (p : W → T)
    (scope : FailureScope G) :
    ScopedCorruptionDecodable F group p scope ↔
      ∀ a b : W, p a ≠ p b → ∀ Φ Ψ : Finset G,
        scope.allowed Φ → scope.allowed Ψ → ¬ GSep F group a b ⊆ Φ ∪ Ψ := by
  rw [← scoped_corruption_pairwise_iff]
  classical
  constructor
  · rintro ⟨dec, hdec⟩ r a b ha hb
    exact (hdec a r ha).symm.trans (hdec b r hb)
  · intro hunique
    let w₀ : W := Classical.choice D.inhabitedWorlds
    let dec : ((γ : G) → Transcript F group γ) → T :=
      fun r => if h : ∃ a : W, ScopedCorruption scope (codeword F group a) r
        then p (Classical.choose h) else p w₀
    refine ⟨dec, ?_⟩
    intro a r ha
    have hex : ∃ b : W, ScopedCorruption scope (codeword F group b) r := ⟨a, ha⟩
    change (if h : ∃ b : W, ScopedCorruption scope (codeword F group b) r
      then p (Classical.choose h) else p w₀) = p a
    rw [dif_pos hex]
    exact hunique r _ a (Classical.choose_spec hex) ha

/-- The cardinal specialization recovers the actual T2.1 target-distance criterion. -/
theorem scoped_corruption_cardinal_decoder_iff {G : Type y} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type z} (p : W → T) (b : ℕ) :
    ScopedCorruptionDecodable F group p (cardinalScope G b) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p := by
  simpa only [ScopedCorruptionDecodable, ScopedCorruption, cardinalScope, Corruption] using
    T2_1_corruption_decoder_iff F group p b

/-- For cardinal scopes the union-separator formulation is the `2b+1` bound. -/
theorem cardinal_union_separator_iff_targetDistance {G : Type y}
    [Fintype G] [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    {T : Type z} (p : W → T) (b : ℕ) :
    (∀ a c : W, p a ≠ p c → ∀ Φ Ψ : Finset G,
      Φ.card ≤ b → Ψ.card ≤ b → ¬ GSep F group a c ⊆ Φ ∪ Ψ) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p :=
  (scoped_corruption_decoder_iff F group p (cardinalScope G b)).symm.trans
    (scoped_corruption_cardinal_decoder_iff F group p b)

/-- Identifiability bounds the attained target values by the full product of the
selected reading alphabets. Unselected alphabets need not be finite. -/
theorem identifiable_target_card_le_product (F : PublicTestSet D) {T : Type z}
    (p : W → T) (hident : Identifiable F p)
    (hfinite : ∀ t ∈ F.tests, Finite (D.Value t)) :
    Nat.card (Set.range p) ≤ ∏ t ∈ F.tests, Nat.card (D.Value t) := by
  classical
  letI : ∀ t : ↑F.tests, Finite (D.Value t.1) := fun t => hfinite t.1 t.2
  let f : Set.range p → ((t : ↑F.tests) → D.Value t.1) :=
    fun a => pooled F (Classical.choose a.2)
  have hinj : Function.Injective f := by
    intro a b hab
    have hp : p (Classical.choose a.2) = p (Classical.choose b.2) :=
      hident _ _ ((pooled_eq_iff F _ _).mp hab)
    exact Subtype.ext ((Classical.choose_spec a.2).symm.trans
      (hp.trans (Classical.choose_spec b.2)))
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_pi] at hcard
  simpa only [Finset.prod_coe_sort F.tests (fun t => Nat.card (D.Value t))] using hcard

/-- Binary selected alphabets imply `k ≤ 2^|F|`, the integer form of the
logarithmic test-count lower bound. Their finiteness follows from cardinality two. -/
theorem identifiable_target_card_le_two_pow (F : PublicTestSet D) {T : Type z}
    (p : W → T) (hident : Identifiable F p)
    (hbinary : ∀ t ∈ F.tests, Nat.card (D.Value t) = 2) :
    Nat.card (Set.range p) ≤ 2 ^ F.tests.card := by
  have hfinite : ∀ t ∈ F.tests, Finite (D.Value t) := by
    intro t ht
    apply Nat.finite_of_card_ne_zero
    rw [hbinary t ht]
    decide
  have h := identifiable_target_card_le_product F p hident hfinite
  have hprod : (∏ t ∈ F.tests, Nat.card (D.Value t)) = 2 ^ F.tests.card := by
    calc
      (∏ t ∈ F.tests, Nat.card (D.Value t)) = ∏ _ ∈ F.tests, (2 : ℕ) :=
        Finset.prod_congr rfl hbinary
      _ = _ := by simp
  rw [hprod] at h
  exact h

/-- A reached-image map commuting with both readouts is automatically surjective. -/
theorem commuting_readout_map_surjective (F G : PublicTestSet D)
    (ψ : Set.range (pooled F) → Set.range (pooled G))
    (hψ : ∀ a : W, ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩) :
    Function.Surjective ψ := by
  intro y
  obtain ⟨a, ha⟩ := y.2
  refine ⟨⟨pooled F a, ⟨a, rfl⟩⟩, ?_⟩
  exact (hψ a).trans (Subtype.ext ha)

/-- Every commuting map on reached readouts is unique, even before surjectivity
is requested. -/
theorem commuting_readout_map_unique (F G : PublicTestSet D)
    (ψ χ : Set.range (pooled F) → Set.range (pooled G))
    (hψ : ∀ a : W, ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩)
    (hχ : ∀ a : W, χ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩) : ψ = χ := by
  funext y
  obtain ⟨a, ha⟩ := y.2
  have hy : y = ⟨pooled F a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
  rw [hy, hψ a, hχ a]

/-- Verified XIV: a readout-commuting surjection exists exactly when the first
public kernel is included in the second. -/
theorem readout_surjection_iff_kernel (F G : PublicTestSet D) :
    (∃ ψ : Set.range (pooled F) → Set.range (pooled G),
      Function.Surjective ψ ∧
        ∀ a : W, ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩) ↔
      (∀ a b : W, publicKernel F a b → publicKernel G a b) := by
  classical
  constructor
  · rintro ⟨ψ, _, hψ⟩ a b hker
    have heq : (⟨pooled F a, ⟨a, rfl⟩⟩ : Set.range (pooled F)) =
        ⟨pooled F b, ⟨b, rfl⟩⟩ := Subtype.ext ((pooled_eq_iff F a b).mpr hker)
    have hm := congrArg ψ heq
    rw [hψ a, hψ b] at hm
    exact (pooled_eq_iff G a b).mp (congrArg Subtype.val hm)
  · intro hker
    let ψ : Set.range (pooled F) → Set.range (pooled G) :=
      fun y => ⟨pooled G (Classical.choose y.2), ⟨Classical.choose y.2, rfl⟩⟩
    have hψ (a : W) : ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩ := by
      apply Subtype.ext
      apply (pooled_eq_iff G _ _).mpr
      apply hker
      exact (pooled_eq_iff F _ _).mp (Classical.choose_spec
        (show pooled F a ∈ Set.range (pooled F) from ⟨a, rfl⟩))
    exact ⟨ψ, commuting_readout_map_surjective F G ψ hψ, hψ⟩

/-- Under kernel inclusion, exactly one reached-image surjection commutes. -/
theorem readout_surjection_existsUnique (F G : PublicTestSet D)
    (hker : ∀ a b : W, publicKernel F a b → publicKernel G a b) :
    _root_.ExistsUnique (fun ψ : Set.range (pooled F) → Set.range (pooled G) =>
      Function.Surjective ψ ∧
        ∀ a : W, ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩) := by
  obtain ⟨ψ, hsurj, hψ⟩ := (readout_surjection_iff_kernel F G).mpr hker
  refine ⟨ψ, ⟨hsurj, hψ⟩, ?_⟩
  intro χ hχ
  exact commuting_readout_map_unique F G χ ψ hχ.2 hψ

/-- Applying the surjection criterion in both directions recovers D4's exact
public-transport theorem, for the actual `PublicTransport` type. -/
theorem transport_iff_bidirectional_readout_surjections (F G : PublicTestSet D) :
    Nonempty (PublicTransport F G) ↔
      (∃ ψ : Set.range (pooled F) → Set.range (pooled G), Function.Surjective ψ ∧
        ∀ a : W, ψ ⟨pooled F a, ⟨a, rfl⟩⟩ = ⟨pooled G a, ⟨a, rfl⟩⟩) ∧
      (∃ χ : Set.range (pooled G) → Set.range (pooled F), Function.Surjective χ ∧
        ∀ a : W, χ ⟨pooled G a, ⟨a, rfl⟩⟩ = ⟨pooled F a, ⟨a, rfl⟩⟩) := by
  rw [T4_1_transport_iff_kernel, readout_surjection_iff_kernel, readout_surjection_iff_kernel]
  constructor
  · intro h
    exact ⟨fun a b => (h a b).mp, fun a b => (h a b).mpr⟩
  · rintro ⟨hf, hg⟩ a b
    exact ⟨hf a b, hg a b⟩

end Tests

namespace FourValuedTest

/-- One lawful test occurrence reports the entire four-valued world. -/
def data : LawfulTests (Fin 4) Unit (fun _ => Unit) Unit where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions _ := inferInstance
  kind _ := ⟨(), ()⟩
  Report _ := Fin 4
  Value _ := Fin 4
  raw _ a := a
  measurand _ a := a
  decode _ r := r
  calibrated _ _ := rfl
  record := ⟨1, fun _ => Fin 4⟩
  field _ := 0
  fieldIdentification _ := rfl
  bridge _ r := r
  export_agrees _ _ := rfl

def panel : PublicTestSet data := ⟨{()}⟩

/-- A single four-valued test identifies four attained targets, violating the
binary bound `k ≤ 2^|F|` when the binary-alphabet premise is omitted. -/
theorem one_test_four_targets :
    Identifiable panel (fun a : Fin 4 => a) ∧ panel.tests.card = 1 ∧
    Nat.card (data.Value ()) = 4 ∧ Nat.card (Set.range (fun a : Fin 4 => a)) = 4 ∧
    ¬ Nat.card (Set.range (fun a : Fin 4 => a)) ≤ 2 ^ panel.tests.card := by
  have hident : Identifiable panel (fun a : Fin 4 => a) := by
    intro a b h
    exact h () (by simp [panel])
  have htargets : Nat.card (Set.range (fun a : Fin 4 => a)) = 4 := by
    simp
  refine ⟨hident, ?_, ?_, htargets, ?_⟩
  · simp [panel]
  · simp [data]
  · simp [panel]

end FourValuedTest
end PublicObjectivity.General
