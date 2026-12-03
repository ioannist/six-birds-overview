import PublicObjectivity.Core

namespace PublicObjectivity.Witnesses

/-- Three lawfully calibrated display occurrences, one per instrument, all
measuring the admitted Boolean world. -/
def displayTests : LawfulTests Bool (Fin 3) (fun _ => Unit) (Fin 3) where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions := fun _ => inferInstance
  kind t := ⟨t, ()⟩
  Report _ := Bool
  Value _ := Bool
  raw _ w := w
  measurand _ w := w
  decode _ b := b
  calibrated _ _ := rfl
  record := { count := 1, fieldType := fun _ => Bool }
  field _ := 0
  fieldIdentification _ := rfl
  bridge _ b := b
  export_agrees _ _ := rfl

def displaySet : PublicTestSet displayTests := ⟨Finset.univ⟩

def independentGroup : Fin 3 → Fin 3 := id
def sharedGroup : Fin 3 → Unit := fun _ => ()

private theorem display_group_ne (a b : Bool) (hab : a ≠ b)
    (g : Fin 3) :
    codeword displaySet independentGroup a g ≠
      codeword displaySet independentGroup b g := by
  intro h
  have hv := congrFun h ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
  exact hab hv

private theorem shared_group_ne (a b : Bool) (hab : a ≠ b)
    (g : Unit) :
    codeword displaySet sharedGroup a g ≠
      codeword displaySet sharedGroup b g := by
  intro h
  have hv := congrFun h ⟨0, ⟨Finset.mem_univ _, rfl⟩⟩
  exact hab hv

/-- The D4-D6 group distance counts all three independent source groups. -/
theorem W_D4_2_group_distance_three :
    groupDistance displaySet independentGroup false true = 3 := by
  classical
  change ((Finset.univ.filter (fun g : Fin 3 =>
    codeword displaySet independentGroup false g ≠
    codeword displaySet independentGroup true g)).card) = 3
  simp [display_group_ne]

/-- The same three displays collapse to one shared failure group. -/
theorem W_D4_2_group_distance_one :
    groupDistance displaySet sharedGroup false true = 1 := by
  classical
  change ((Finset.univ.filter (fun g : Unit =>
    codeword displaySet sharedGroup false g ≠
    codeword displaySet sharedGroup true g)).card) = 1
  simp [shared_group_ne]

private theorem boolean_target_distance {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) :
    targetDistance displaySet group (id : Bool → Bool) =
      groupDistance displaySet group false true := by
  classical
  have hset : {d : ℕ∞ | ∃ a b : Bool, (id : Bool → Bool) a ≠ id b ∧
      d = groupDistance displaySet group a b} =
      {((groupDistance displaySet group false true : ℕ) : ℕ∞)} := by
    ext d
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      cases a <;> cases b <;> simp at hab ⊢
      · exact hammingDist_comm
          (codeword displaySet group true) (codeword displaySet group false)
    · intro hd
      have heq : d = groupDistance displaySet group false true := by simpa using hd
      exact ⟨false, true, by decide, heq⟩
  change sInf {d : ℕ∞ | ∃ a b : Bool, (id : Bool → Bool) a ≠ id b ∧
    d = groupDistance displaySet group a b} = _
  rw [hset]
  simp

/-- Exact D4-D6 target distances for the two group assignments. -/
theorem W_D4_2_D4_target_distances :
    targetDistance displaySet independentGroup (id : Bool → Bool) = 3 ∧
    targetDistance displaySet sharedGroup (id : Bool → Bool) = 1 := by
  constructor
  · rw [boolean_target_distance, W_D4_2_group_distance_three]
    rfl
  · rw [boolean_target_distance, W_D4_2_group_distance_one]
    rfl

/-- Three independently scoped group coordinates encode one Boolean target. -/
def tripleCode (b : Bool) : Fin 3 → Bool := fun _ => b

/-- All three displays share one corruptible upstream group coordinate. -/
def sharedCode (b : Bool) : Unit → (Fin 3 → Bool) := fun _ _ => b

/-- Known erasure uniquely recovers the target from surviving coordinates. -/
def ErasureUnique {G : Type*} [Fintype G] [DecidableEq G]
    {V : G → Type*} (c : Bool → (g : G) → V g) (b : ℕ) : Prop :=
  ∀ (E : Finset G), E.card ≤ b → ∀ a a' : Bool,
    (∀ g ∉ E, c a g = c a' g) → a = a'

/-- Unknown corruption uniquely decodes every report within the budget. -/
def CorruptionUnique {G : Type*} [Fintype G] [DecidableEq G]
    {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) (b : ℕ) : Prop :=
  ∀ r : (g : G) → V g, ∀ a a' : Bool,
    hammingDist (c a) r ≤ b → hammingDist (c a') r ≤ b → a = a'

/-- W-D4-2: the independent triple has group distance three and exactly
the stated erasure and corruption thresholds. -/
theorem W_D4_2_triple_thresholds :
    hammingDist (tripleCode false) (tripleCode true) = 3 ∧
    ErasureUnique tripleCode 2 ∧ ¬ ErasureUnique tripleCode 3 ∧
    CorruptionUnique tripleCode 1 ∧ ¬ CorruptionUnique tripleCode 2 := by
  classical
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro E hE a a' hmatch
    by_contra hne
    have hall : ∀ g : Fin 3, g ∈ E := by
      intro g
      by_contra hg
      have hv := hmatch g hg
      cases a <;> cases a' <;> simp [tripleCode] at hv hne
    have hsubset : (Finset.univ : Finset (Fin 3)) ⊆ E := by
      intro g _; exact hall g
    have hc : 3 ≤ E.card := by
      simpa using Finset.card_le_card hsubset
    omega
  · intro h
    have hv := h Finset.univ (by decide) false true (by simp)
    exact Bool.false_ne_true hv
  · intro r a a' ha ha'
    by_contra hne
    have hd : hammingDist (tripleCode a) (tripleCode a') = 3 := by
      cases a <;> cases a' <;> simp at hne <;> decide
    have htri := hammingDist_triangle (tripleCode a) r (tripleCode a')
    rw [hammingDist_comm r] at htri
    omega
  · intro h
    let r : Fin 3 → Bool := fun i => decide (i = 0)
    have h0 : hammingDist (tripleCode false) r ≤ 2 := by decide
    have h1 : hammingDist (tripleCode true) r ≤ 2 := by decide
    exact Bool.false_ne_true (h r false true h0 h1)

/-- W-D4-2: one shared source gives one group coordinate, distance one,
and cannot tolerate one arbitrary corruption. -/
theorem W_D4_2_shared_source :
    hammingDist (sharedCode false) (sharedCode true) = 1 ∧
    ¬ CorruptionUnique sharedCode 1 := by
  classical
  refine ⟨by decide, ?_⟩
  intro h
  have h0 : hammingDist (sharedCode false) (sharedCode false) ≤ 1 := by simp
  have h1 : hammingDist (sharedCode true) (sharedCode false) ≤ 1 := by decide
  exact Bool.false_ne_true (h (sharedCode false) false true h0 h1)

end PublicObjectivity.Witnesses

namespace PublicObjectivity.Witnesses

/-- All group failures are prospectively admitted; cardinal budgets are
imposed separately by the decoding claim. -/
def allGroupFailures (G : Type*) [DecidableEq G] : FailureScope G where
  allowed _ := True

/-- One decoder must recover every world after every known erasure of at most
`b` D4 group coordinates. -/
def D4ErasureDecodable {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) (b : ℕ) : Prop :=
  ∃ decode : (E : Erasure (allGroupFailures G)) →
      ((g : G) → Option (Transcript displaySet group g)) → Bool,
    ∀ E, E.failed.card ≤ b → ∀ w : Bool,
      decode E (E.report (codeword displaySet group w)) = w

/-- One decoder must recover every world from every D4 corruption report of
at most `b` unknown group coordinates. -/
def D4CorruptionDecodable {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) (b : ℕ) : Prop :=
  ∃ decode : ((g : G) → Transcript displaySet group g) → Bool,
    ∀ (r : (g : G) → Transcript displaySet group g) (w : Bool),
      Corruption b (codeword displaySet group w) r → decode r = w

private theorem erasure_decoder_of_unique {G : Type*} [Fintype G]
    [DecidableEq G] (group : Fin 3 → G) (b : ℕ)
    (hunique : ∀ (E : Erasure (allGroupFailures G)), E.failed.card ≤ b →
      ∀ a a' : Bool,
        E.report (codeword displaySet group a) =
          E.report (codeword displaySet group a') → a = a') :
    D4ErasureDecodable group b := by
  classical
  let decode : (E : Erasure (allGroupFailures G)) →
      ((g : G) → Option (Transcript displaySet group g)) → Bool :=
    fun E r => if h : ∃ w : Bool, E.report (codeword displaySet group w) = r
      then Classical.choose h else false
  refine ⟨decode, ?_⟩
  intro E hE w
  have hex : ∃ w' : Bool, E.report (codeword displaySet group w') =
      E.report (codeword displaySet group w) := ⟨w, rfl⟩
  change (if h : ∃ w' : Bool, E.report (codeword displaySet group w') =
      E.report (codeword displaySet group w) then Classical.choose h else false) = w
  rw [dif_pos hex]
  exact hunique E hE _ w (Classical.choose_spec hex)

private theorem corruption_decoder_of_unique {G : Type*} [Fintype G]
    [DecidableEq G] (group : Fin 3 → G) (b : ℕ)
    (hunique : ∀ r : (g : G) → Transcript displaySet group g,
      ∀ a a' : Bool, Corruption b (codeword displaySet group a) r →
        Corruption b (codeword displaySet group a') r → a = a') :
    D4CorruptionDecodable group b := by
  classical
  let decode : ((g : G) → Transcript displaySet group g) → Bool :=
    fun r => if h : ∃ w : Bool, Corruption b (codeword displaySet group w) r
      then Classical.choose h else false
  refine ⟨decode, ?_⟩
  intro r w hw
  have hex : ∃ w' : Bool, Corruption b (codeword displaySet group w') r :=
    ⟨w, hw⟩
  change (if h : ∃ w' : Bool, Corruption b (codeword displaySet group w') r
    then Classical.choose h else false) = w
  rw [dif_pos hex]
  exact hunique r _ w (Classical.choose_spec hex) hw

private def independentProjection
    (r : (g : Fin 3) → Transcript displaySet independentGroup g) :
    Fin 3 → Bool :=
  fun g => r g ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩

private theorem projected_corruption (b : ℕ) (w : Bool)
    (r : (g : Fin 3) → Transcript displaySet independentGroup g)
    (h : Corruption b (codeword displaySet independentGroup w) r) :
    hammingDist (tripleCode w) (independentProjection r) ≤ b := by
  classical
  rcases h with ⟨failed, hcard, hagree⟩
  change (Finset.univ.filter (fun g : Fin 3 =>
    tripleCode w g ≠ independentProjection r g)).card ≤ b
  have hsub : (Finset.univ.filter (fun g : Fin 3 =>
      tripleCode w g ≠ independentProjection r g)) ⊆ failed := by
    intro g hg
    by_contra hnot
    have heq := congrFun (hagree g hnot)
      ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Finset.mem_filter.mp hg).2 (by
      simpa [independentProjection, tripleCode] using heq.symm)
  exact (Finset.card_le_card hsub).trans hcard

/-- W-D4-2: the actual D4 grouped code has a decoder after two known
erasures, and none after three known erasures. -/
theorem W_D4_2_D4_erasure_threshold :
    D4ErasureDecodable independentGroup 2 ∧
      ¬ D4ErasureDecodable independentGroup 3 := by
  constructor
  · apply erasure_decoder_of_unique
    intro E hE a a' hreport
    apply W_D4_2_triple_thresholds.2.1 E.failed hE a a'
    intro g hg
    have hgroup := congrFun hreport g
    have htrans : codeword displaySet independentGroup a g =
        codeword displaySet independentGroup a' g := by
      simpa [Erasure.report, hg] using hgroup
    exact congrFun htrans ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
  · intro h
    let E : Erasure (allGroupFailures (Fin 3)) := ⟨Finset.univ, trivial⟩
    obtain ⟨decode, hdecode⟩ := h
    have hE : E.failed.card ≤ 3 := by decide
    have hsame : E.report (codeword displaySet independentGroup false) =
        E.report (codeword displaySet independentGroup true) := by
      funext g
      simp [Erasure.report, E]
    have hfalse := hdecode E hE false
    have htrue := hdecode E hE true
    rw [hsame] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- W-D4-2: the actual D4 grouped code corrects one unknown corruption,
but no decoder can correct two. -/
theorem W_D4_2_D4_corruption_threshold :
    D4CorruptionDecodable independentGroup 1 ∧
      ¬ D4CorruptionDecodable independentGroup 2 := by
  constructor
  · apply corruption_decoder_of_unique
    intro r a a' ha ha'
    exact W_D4_2_triple_thresholds.2.2.2.1
      (independentProjection r) a a'
      (projected_corruption 1 a r ha)
      (projected_corruption 1 a' r ha')
  · intro h
    let r : (g : Fin 3) → Transcript displaySet independentGroup g :=
      fun g => if g = 0 then codeword displaySet independentGroup true g
        else codeword displaySet independentGroup false g
    have hfalse : Corruption 2 (codeword displaySet independentGroup false) r := by
      refine ⟨{0}, by decide, ?_⟩
      intro g hg
      have hneq : g ≠ 0 := by simpa using hg
      simp [r, hneq]
    have htrue : Corruption 2 (codeword displaySet independentGroup true) r := by
      refine ⟨{1, 2}, by decide, ?_⟩
      intro g hg
      have hg0 : g = 0 := by fin_cases g <;> simp_all
      subst g
      simp [r]
    obtain ⟨decode, hdecode⟩ := h
    exact Bool.false_ne_true ((hdecode r false hfalse).symm.trans
      (hdecode r true htrue))

/-- W-D4-2: one shared upstream group cannot correct even one D4
corruption, since both worlds admit the same corrupted report. -/
theorem W_D4_2_D4_shared_corruption_failure :
    ¬ D4CorruptionDecodable sharedGroup 1 := by
  intro h
  let r := codeword displaySet sharedGroup false
  have hfalse : Corruption 1 (codeword displaySet sharedGroup false) r := by
    refine ⟨Finset.univ, by decide, ?_⟩
    intro g hg
    simp at hg
  have htrue : Corruption 1 (codeword displaySet sharedGroup true) r := by
    refine ⟨Finset.univ, by decide, ?_⟩
    intro g hg
    simp at hg
  obtain ⟨decode, hdecode⟩ := h
  exact Bool.false_ne_true ((hdecode r false hfalse).symm.trans
    (hdecode r true htrue))

end PublicObjectivity.Witnesses

namespace PublicObjectivity.Witnesses

/-- The D4-D6 target-distance formula for a binary target code. -/
noncomputable def binaryTargetDistance {G : Type*} [Fintype G]
    [DecidableEq G] {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧ d = hammingDist (c a) (c b)}

private theorem binary_target_distance_eq {G : Type*} [Fintype G]
    [DecidableEq G] {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) :
    binaryTargetDistance c = hammingDist (c false) (c true) := by
  classical
  have hset : {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧
      d = hammingDist (c a) (c b)} =
      {((hammingDist (c false) (c true) : ℕ) : ℕ∞)} := by
    ext d
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      cases a <;> cases b <;> simp at hab ⊢
      · exact hammingDist_comm (c true) (c false)
    · intro hd
      have heq : d = hammingDist (c false) (c true) := by simpa using hd
      exact ⟨false, true, by decide, heq⟩
  change sInf {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧
    d = hammingDist (c a) (c b)} = _
  rw [hset]
  simp

/-- W-D4-2: the exact target distances are three independent groups and
one shared-source group; these use the `ℕ∞` constant-target convention. -/
theorem W_D4_2_target_distances :
    binaryTargetDistance tripleCode = 3 ∧
    binaryTargetDistance sharedCode = 1 := by
  constructor
  · rw [binary_target_distance_eq]
    decide
  · rw [binary_target_distance_eq]
    decide

end PublicObjectivity.Witnesses
