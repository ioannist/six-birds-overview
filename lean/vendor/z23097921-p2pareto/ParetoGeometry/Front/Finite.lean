import ParetoGeometry.Front.Core

universe u v w

namespace ParetoGeometry.Front
variable {A : Type u} {C : Type v}

/-- The list induction is the generic-order version of P8's finite proof.
It does not presume a scalar rank, a finite cost space, or global well-foundedness. -/
theorem exists_efficient (O : CostOrder C) (D : CandidateContext A C) :
    ∀ xs : List A, (∃ a, Listed D xs a) → ∃ m, Efficient O D xs m := by
  classical
  intro xs
  induction xs with
  | nil =>
    rintro ⟨a,ha,_⟩
    simp at ha
  | cons h t ih =>
    intro hex
    by_cases ht : ∃ a, Listed D t a
    · obtain ⟨m,hm⟩ := ih ht
      by_cases hh : D.Feasible h ∧ O.Strict (D.cost h) (D.cost m)
      · refine ⟨h,⟨by simp,hh.1,?_⟩⟩
        intro b hb hf hd
        have casesB : b = h ∨ b ∈ t := by simpa using hb
        rcases casesB with rfl | hb
        · exact O.strict_irrefl _ hd
        · exact hm.undominated b hb hf (O.strict_trans hd hh.2)
      · refine ⟨m,⟨by simp [hm.mem],hm.feasible,?_⟩⟩
        intro b hb hf hd
        have casesB : b = h ∨ b ∈ t := by simpa using hb
        rcases casesB with rfl | hb
        · exact hh ⟨hf,hd⟩
        · exact hm.undominated b hb hf hd
    · have hfeas : D.Feasible h := by
        obtain ⟨a,ha,hf⟩ := hex
        have casesA : a = h ∨ a ∈ t := by simpa using ha
        rcases casesA with rfl | ha
        · exact hf
        · exact False.elim (ht ⟨a,ha,hf⟩)
      refine ⟨h,⟨by simp,hfeas,?_⟩⟩
      intro b hb hf hd
      have casesB : b = h ∨ b ∈ t := by simpa using hb
      rcases casesB with rfl | hb
      · exact O.strict_irrefl _ hd
      · exact ht ⟨b,hb,hf⟩

/-- PG-T0.min. Every feasible listed candidate has a minimum below it. -/
theorem PG_T0_min (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) {a : A} (ha : Listed D xs a) :
    ∃ m, Efficient O D xs m ∧ O.le (D.cost m) (D.cost a) := by
  classical
  let below := xs.filter (fun b => decide (O.le (D.cost b) (D.cost a)))
  have hb : a ∈ below := by simp [below,ha.1,O.refl]
  obtain ⟨m,hm⟩ := exists_efficient O D below ⟨a,hb,ha.2⟩
  have hmdata : m ∈ xs ∧ O.le (D.cost m) (D.cost a) := by
    simpa [below] using hm.mem
  refine ⟨m,⟨hmdata.1,hm.feasible,?_⟩,hmdata.2⟩
  intro b hbx hbf hbm
  have hba := O.trans hbm.1 hmdata.2
  have hbb : b ∈ below := by simp [below,hbx,hba]
  exact hm.undominated b hbb hbf hbm

/-- Found data is in Type; absence is a proved finite rejection. -/
inductive Search (P : A → Prop) (xs : List A) where
  | found (a : A) (mem : a ∈ xs) (holds : P a)
  | absent (noWitness : ∀ a, a ∈ xs → ¬ P a)

def search (P : A → Prop) [DecidablePred P] : (xs : List A) → Search P xs
  | [] => .absent (by intro a h; simp at h)
  | h :: t =>
    if hp : P h then .found h (by simp) hp
    else match search P t with
      | .found a ha hpa => .found a (by simp [ha]) hpa
      | .absent hn => .absent (by
          intro a ha hpa
          have casesA : a = h ∨ a ∈ t := by simpa using ha
          rcases casesA with rfl | ha
          · exact hp hpa
          · exact hn a ha hpa)

def Undominated (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (a : A) : Prop :=
  ∀ b, b ∈ xs → D.Feasible b → ¬ O.Strict (D.cost b) (D.cost a)

def undominatedDecidable (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A) (a : A) :
    Decidable (Undominated O D xs a) := by
  letI : ∀ b, Decidable (O.Strict (D.cost b) (D.cost a)) := fun b =>
    inferInstanceAs (Decidable (O.le (D.cost b) (D.cost a) ∧ ¬ O.le (D.cost a) (D.cost b)))
  exact match search (fun b => D.Feasible b ∧ O.Strict (D.cost b) (D.cost a)) xs with
    | .found b hb hd => isFalse (fun hn => hn b hb hd.1 hd.2)
    | .absent hn => isTrue (fun b hb hf hd => hn b hb ⟨hf,hd⟩)

/-- Pairwise exact filter; no cardinality, order-totality, or choice oracle. -/
def computedFront (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A) : List A :=
  xs.filter (fun a => @decide (D.Feasible a ∧ Undominated O D xs a)
    (by letI := undominatedDecidable O D xs a; infer_instance))

theorem computedFront_spec (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A) (a : A) :
    a ∈ computedFront O D xs ↔ Efficient O D xs a := by
  constructor
  · intro h
    have h' : a ∈ xs ∧ D.Feasible a ∧ Undominated O D xs a := by
      simpa [computedFront] using h
    exact ⟨h'.1,h'.2.1,h'.2.2⟩
  · intro h
    have h' : a ∈ xs ∧ D.Feasible a ∧ Undominated O D xs a :=
      ⟨h.mem,h.feasible,h.undominated⟩
    simpa [computedFront] using h'

/-- Executable witness selection below one feasible candidate. Enumeration is
only a serialization choice; no invariant canonical selector is claimed. -/
def dominatingMinimum (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A)
    (a : A) (ha : Listed D xs a) :
    {m : A // Efficient O D xs m ∧ O.le (D.cost m) (D.cost a)} :=
  match search (fun m => O.le (D.cost m) (D.cost a)) (computedFront O D xs) with
  | .found m hm hle => ⟨m,(computedFront_spec O D xs m).1 hm,hle⟩
  | .absent hn => False.elim (by
    obtain ⟨m,hm,hle⟩ := PG_T0_min O D xs ha
    exact hn m ((computedFront_spec O D xs m).2 hm) hle)

/-- Extensional catalog reordering/duplicate erasure preserves candidate front
membership; repeated occurrences are not distinct tagged candidates. -/
theorem efficient_catalog_ext (O : CostOrder C) (D : CandidateContext A C)
    (xs ys : List A) (h : ∀ a, a ∈ xs ↔ a ∈ ys) (a : A) :
    Efficient O D xs a ↔ Efficient O D ys a := by
  constructor
  · intro ha
    exact ⟨(h a).1 ha.mem,ha.feasible,fun b hb hf => ha.undominated b ((h b).2 hb) hf⟩
  · intro ha
    exact ⟨(h a).2 ha.mem,ha.feasible,fun b hb hf => ha.undominated b ((h b).1 hb) hf⟩
/-- Reapplying the exact filter does not change candidate membership. -/
theorem computedFront_idempotent_membership (O : CostOrder C)
    (D : CandidateContext A C) [DecidablePred D.Feasible] [DecidableRel O.le]
    (xs : List A) (a : A) :
    a ∈ computedFront O D (computedFront O D xs) ↔ a ∈ computedFront O D xs := by
  constructor
  · intro ha
    exact ((computedFront_spec O D (computedFront O D xs) a).1 ha).mem
  · intro ha
    have hm := (computedFront_spec O D xs a).1 ha
    apply (computedFront_spec O D (computedFront O D xs) a).2
    refine ⟨ha,hm.feasible,?_⟩
    intro b hb hf hd
    exact hm.undominated b ((computedFront_spec O D xs b).1 hb).mem hf hd

end ParetoGeometry.Front
