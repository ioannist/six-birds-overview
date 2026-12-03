import LeverageLayers.Interface
import LeverageLayers.Dependency
namespace LeverageLayers
namespace AND
abbrev F₂ := ZMod 2
abbrev Input := F₂ × F₂
def target (z : Input) : F₂ := z.1 * z.2

def affine : Interface Input Input F₂ where
  q := id
  L := F₂ × F₂ × F₂
  ev := fun a z => a.1 * z.1 + a.2.1 * z.2 + a.2.2
  cost := fun _ => 0
  B := none

def polynomial : Interface Input Input F₂ where
  q := id
  L := MvPolynomial (Fin 2) F₂
  ev := fun p z => MvPolynomial.eval ![z.1, z.2] p
  cost := fun _ => 0
  B := none

/-- L1-T6: affine unavailability over ZMod 2. -/
theorem affine_unavailable : ¬affine.Avail target := by
  rintro ⟨⟨a,b,c⟩, _, h⟩
  have h₀ := h (0,0)
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  have h₃ := h (1,1)
  simp [affine, target] at h₀ h₁ h₂ h₃
  simp_all

/-- L1-T6: the frozen full polynomial interface realizes XY. -/
theorem polynomial_available : polynomial.Avail target := by
  refine ⟨MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2), True.intro, ?_⟩
  intro z
  simp [polynomial, target]

theorem strict_gain : StrictGain affine polynomial target :=
  ⟨affine_unavailable, polynomial_available⟩

theorem no_information (s : Input → F₂) : ¬InformationObstruction affine.q s :=
  injective_no_information id Function.injective_id s

/-- L1-T8 A2 necessity: even quantities beyond the polynomial language cannot split this lens. -/
theorem a2_necessity_countermodel : StrictGain affine polynomial target ∧
    ∀ {V : Type} (s : Input → V), ¬InformationObstruction (fun z => (affine.q z, target z)) s := by
  refine ⟨strict_gain, ?_⟩
  intro V s
  exact injective_no_information _ (fun _ _ h => congrArg Prod.fst h) s

/-- AT-3: availability gain cannot supply a certificate for the unrelated false target on all inputs. -/
def unrelatedTranslation : Translation Input where
  P := fun z => target z = 1
  Y := Input
  τ := id
  Q := fun z => target z = 1
  faithful := fun _ => Iff.rfl

theorem at3 : StrictGain affine polynomial target ∧
    ¬Nonempty (ClosureCertificate unrelatedTranslation (fun _ => True)) := by
  refine ⟨strict_gain, ?_⟩
  rintro ⟨c⟩
  have h := certificate_soundness unrelatedTranslation c (0,0) True.intro
  simp [unrelatedTranslation, target] at h
/-- A new target separates (0,0) and (0,1), although their gained quantities agree. -/
def independentTranslation : Translation Input where
  P := fun z => z.2 = 0
  Y := Input
  τ := id
  Q := fun z => z.2 = 0
  faithful := fun _ => Iff.rfl

theorem independent_not_determined :
    ¬∃ g : F₂ → Prop, ∀ z, independentTranslation.P z ↔ g (target z) := by
  rintro ⟨g, h⟩
  have h0 := (h (0,0)).mp (by simp [independentTranslation])
  have h1 := (h (0,1)).mpr (by simpa [target] using h0)
  norm_num [independentTranslation] at h1

theorem independent_not_level_set (a : F₂) :
    ¬∀ z, independentTranslation.P z ↔ target z = a :=
  fun h => independent_not_determined ⟨fun v => v = a, h⟩

theorem at3_independent : StrictGain affine polynomial target ∧
    (¬∃ g : F₂ → Prop, ∀ z, independentTranslation.P z ↔ g (target z)) ∧
    ¬Nonempty (ClosureCertificate independentTranslation (fun _ => True)) := by
  refine ⟨strict_gain, independent_not_determined, ?_⟩
  rintro ⟨c⟩
  have h := certificate_soundness independentTranslation c (0,1) True.intro
  norm_num [independentTranslation] at h
end AND

namespace A1
/-- Divisibility on the six residues uses their canonical representatives. -/
abbrev t (n : ZMod 6) : Prop := 2 ∣ n.val ∨ 3 ∣ n.val
abbrev s (n : ZMod 6) : ZMod 2 := n.val
abbrev g (v : ZMod 2) : Prop := v = 0

theorem countermodel :
    LessMore.FactorsThrough (fun n : ZMod 6 => (n, t n)) s ∧
    (∀ n, g (s n) → t n) ∧ ¬(∀ n, t n → g (s n)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun o => s o.val.1, fun _ => rfl⟩
  · decide
  · decide

/-- Canonical-representative divisibility agrees with divisibility in ZMod 6. -/
theorem residue_divisibility : ∀ n : ZMod 6,
    t n ↔ (2 : ZMod 6) ∣ n ∨ (3 : ZMod 6) ∣ n := by
  simp only [dvd_def]
  decide

/-- L1-T8 A1 also at the literal residue-ring divisibility statement. -/
theorem countermodel_frozen :
    LessMore.FactorsThrough
      (fun n : ZMod 6 => (n, (2 : ZMod 6) ∣ n ∨ (3 : ZMod 6) ∣ n)) s ∧
    (∀ n, g (s n) → (2 : ZMod 6) ∣ n ∨ (3 : ZMod 6) ∣ n) ∧
    ¬(∀ n, ((2 : ZMod 6) ∣ n ∨ (3 : ZMod 6) ∣ n) → g (s n)) := by
  refine ⟨⟨fun o => s o.val.1, fun _ => rfl⟩, ?_, ?_⟩
  · intro n h
    exact (residue_divisibility n).mp (countermodel.2.1 n h)
  · intro h
    exact countermodel.2.2 (fun n hn => h n ((residue_divisibility n).mp hn))
/-- The two additional frozen facts: the original lens alone suffices, and residue 3 fails. -/
theorem countermodel_explicit : LessMore.FactorsThrough (id : ZMod 6 → ZMod 6) s ∧
    LessMore.FactorsThrough (fun n : ZMod 6 => (n, t n)) s ∧
    (∀ n, g (s n) → t n) ∧ t 3 ∧ s 3 = 1 ∧ ¬g (s 3) := by
  refine ⟨⟨fun o => s o.val, fun _ => rfl⟩, countermodel.1, countermodel.2.1, ?_, ?_, ?_⟩ <;> decide

theorem countermodel_frozen_explicit :
    LessMore.FactorsThrough (id : ZMod 6 → ZMod 6) s ∧
    (∀ n, g (s n) → (2 : ZMod 6) ∣ n ∨ (3 : ZMod 6) ∣ n) ∧
    ((2 : ZMod 6) ∣ (3 : ZMod 6) ∨ (3 : ZMod 6) ∣ (3 : ZMod 6)) ∧
    s 3 = 1 ∧ ¬g (s 3) :=
  ⟨countermodel_explicit.1, countermodel_frozen.2.1,
    (residue_divisibility 3).mp countermodel_explicit.2.2.2.1,
    countermodel_explicit.2.2.2.2⟩
end A1

namespace A2Sufficiency
abbrev Input := Unit × Bool
def same : Interface Input Unit Prop where
  q := Prod.fst
  L := Unit
  ev := fun _ _ => True
  cost := fun _ => 0
  B := none
abbrev target (_ : Input) : Prop := True
abbrev quantity (z : Input) : Bool := z.2

theorem countermodel :
    InformationObstruction (fun z => (same.q z, target z)) quantity ∧
    same.Avail target ∧ ¬StrictGain same same target := by
  refine ⟨⟨((),false), ((),true), rfl, by decide⟩, ⟨(), True.intro, fun _ => rfl⟩,
    no_gain_self same target⟩
/-- The entire catalog family: arbitrary base, fiber and base predicate. -/
def familyInterface (B₀ W₀ : Type) (t₀ : B₀ → Prop) : Interface (B₀ × W₀) B₀ Prop where
  q := Prod.fst
  L := Unit
  ev := fun _ b => t₀ b
  cost := fun _ => 0
  B := none

theorem family_countermodel (B₀ W₀ : Type) [Nonempty B₀]
    (hw : ∃ w₁ w₂ : W₀, w₁ ≠ w₂) (t₀ : B₀ → Prop) :
    InformationObstruction (fun z : B₀ × W₀ => (z.1, t₀ z.1)) Prod.snd ∧
    (familyInterface B₀ W₀ t₀).Avail (fun z => t₀ z.1) ∧
    ¬StrictGain (familyInterface B₀ W₀ t₀) (familyInterface B₀ W₀ t₀)
      (fun z => t₀ z.1) := by
  obtain ⟨b⟩ := ‹Nonempty B₀›
  obtain ⟨w₁, w₂, hne⟩ := hw
  exact ⟨⟨(b,w₁), (b,w₂), rfl, hne⟩,
    ⟨(), True.intro, fun _ => rfl⟩, no_gain_self _ _⟩
end A2Sufficiency

namespace Failures
/-- FS1: the circular applicability obligation is precisely the requested conclusion. -/
def hiddenApplicability {X : Type} (P S : X → Prop) (h : ∀ x, S x → P x) : Certificate S P where
  A := X
  e := id
  H := P
  G := P
  applicable := h
  law := fun _ => id
  returns := fun _ _ => id

theorem fs1 {X : Type} (P S : X → Prop) (h : ∀ x, S x → P x) :
    (∀ x, S x → (hiddenApplicability P S h).H ((hiddenApplicability P S h).e x)) ↔
      (∀ x, S x → P x) := by
  rfl

/-- FS2: a constructor that reads the target is explicitly charged its target label. -/
def hiddenConstructor {X : Type} (P : X → Prop) [DecidablePred P] (x : X) : X × Bool :=
  (x, decide (P x))

theorem fs2 {Lab : Type} (target : Lab) (Forb : Set Lab) (h : target ∈ Forb) :
    ¬ForbiddenFree Forb ({target} : Set Lab) := by
  intro hd
  exact Set.disjoint_left.mp hd (Set.mem_singleton target) h

/-- FS3 is the same exact interface-relative obstruction as L1-T6. -/
theorem fs3 : ¬AND.affine.Avail AND.target ∧ AND.polynomial.Avail AND.target := AND.strict_gain

abbrev quadratic (x y : ℚ) := x^2 - y^2

theorem fs4 : (∀ x : ℚ, 0 ≤ quadratic x 0) ∧ quadratic 0 1 = -1 := by
  constructor
  · intro x; simpa using sq_nonneg x
  · norm_num

def symmetricMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;1,0]
theorem fs5 : symmetricMatrix.transpose = symmetricMatrix ∧
    (![1,-1] : Fin 2 → ℚ) ⬝ᵥ symmetricMatrix.mulVec ![1,-1] = -2 := by decide +kernel

theorem fs8 : (∀ y : ZMod 2, y^2 = y) ∧ ¬(∀ x : ℤ, x^2 = x) := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 2
  norm_num at this

abbrev residueObservation (n : ZMod 6) : ZMod 3 := n.val
abbrev residueQuantity (n : ZMod 6) : ZMod 2 := n.val

theorem fs13 : InformationObstruction residueObservation residueQuantity := by
  exact ⟨0,3, by decide, by decide⟩

theorem fs13_not_factor : ¬LessMore.FactorsThrough residueObservation residueQuantity :=
  (information_iff_not_factors _ _).mp fs13

theorem fs14 : |(3/2 : ℚ)| ≤ 2 ∧ ¬|(3/2 : ℚ)| ≤ 1 := by norm_num
end Failures

/-- AT-1 on ZMod 4 as amended, not on ZMod 6. -/
theorem at1 : (∀ n : ZMod 4, n = 0 → n = 0 ∨ n = 2) ∧
    ¬(∀ n : ZMod 4, (n = 0 ∨ n = 2) ↔ n = 0) := by decide
end LeverageLayers
