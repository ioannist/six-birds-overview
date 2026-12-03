import SelfCarried.General.RoundRobin
import SelfCarried.Bootstrap
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

theorem AuditData.available_mono (A : AuditData C) {S T : Finset C}
    (h : S ⊆ T) : A.available S ⊆ A.available T := by
  intro p hp
  obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨ha, h hs.1, h hs.2⟩

theorem Rules.requirements_mono (Q : Rules C R) {S T : Finset C}
    (h : S ⊆ T) : Q.requirements S ⊆ Q.requirements T := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hr).2).trans h⟩, rfl⟩

/-- D1-T5.1: positive completion is inflationary componentwise. -/
theorem Completion.positive_inflationary (Q : Rules C R) (A : AuditData C)
    (D : Completion A) : D.Below (D.positive Q A) := by
  exact ⟨Finset.subset_union_left, Finset.subset_union_left,
    Finset.Subset.rfl, Finset.subset_union_left, Finset.subset_union_left⟩

/-- D1-T5.1: positive completion is monotone componentwise. -/
theorem Completion.positive_mono (Q : Rules C R) (A : AuditData C)
    {D E : Completion A} (h : D.Below E) :
    (D.positive Q A).Below (E.positive Q A) := by
  rcases h with ⟨hS, hAv, hEv, hDu, hRq⟩
  refine ⟨?_, ?_, hEv, ?_, ?_⟩
  · exact (G_mono Q) hS
  · exact Finset.union_subset_union hAv (A.available_mono hS)
  · exact Finset.union_subset_union hDu hS
  · exact Finset.union_subset_union hRq (Q.requirements_mono hS)

/-- D1-T5.1: `n` positive-completion steps from the seed state. -/
def Completion.iter (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (n : Nat) : Completion A :=
  ((Completion.positive Q A)^[n]) (Completion.initial A B)

theorem Completion.iter_zero (Q : Rules C R) (A : AuditData C)
    (B : Finset C) : Completion.iter Q A B 0 = Completion.initial A B := rfl

theorem Completion.iter_succ (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (n : Nat) :
    Completion.iter Q A B (n+1) =
      (Completion.iter Q A B n).positive Q A := by
  simp [Completion.iter, Function.iterate_succ_apply']

theorem Completion.iter_S (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (n : Nat) :
    (Completion.iter Q A B n).S = Q.stage B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Completion.iter_succ]
      simp only [Completion.positive, ih, Rules.stage]

theorem Completion.iter_Ev (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (n : Nat) :
    (Completion.iter Q A B n).Ev = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Completion.iter_succ]; exact ih

theorem Completion.iter_le_canonical_components (Q : Rules C R)
    (A : AuditData C) (B : Finset C) (n : Nat) :
    (Completion.iter Q A B n).S ⊆ Q.reachFinset B ∧
    (Completion.iter Q A B n).Av ⊆ A.available (Q.reachFinset B) ∧
    (Completion.iter Q A B n).Du ⊆ Q.reachFinset B ∧
    (Completion.iter Q A B n).Rq ⊆ Q.requirements (Q.reachFinset B) := by
  have hclosed : Q.reachFinset B ∪ Q.G (Q.reachFinset B) = Q.reachFinset B := by
    simpa only [Rules.reachFinset, Rules.stage] using
      (Q.stage_at_card_plateau B)
  induction n with
  | zero =>
      dsimp [Completion.iter, Completion.initial]
      refine ⟨?_, by simp, by simp, by simp⟩
      exact Q.stage_mono_index B (Nat.zero_le _)
  | succ n ih =>
      rw [Completion.iter_succ]
      rcases ih with ⟨hS, hAv, hDu, hRq⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hclosed]
        exact (G_mono Q) hS
      · exact Finset.union_subset hAv (A.available_mono hS)
      · exact Finset.union_subset hDu hS
      · exact Finset.union_subset hRq (Q.requirements_mono hS)

/-- D1-T5.1: the exact five-component fixed point. -/
def Completion.limit (Q : Rules C R) (A : AuditData C)
    (B : Finset C) : Completion A where
  S := Q.reachFinset B
  Av := A.available (Q.reachFinset B)
  Ev := ∅
  Du := Q.reachFinset B
  Rq := Q.requirements (Q.reachFinset B)
  available_permitted := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  accepted_available := by simp
  accepted_passes := by simp

theorem Completion.iter_card_saturated (Q : Rules C R) (A : AuditData C)
    (B : Finset C) :
    Completion.iter Q A B (Fintype.card C + 1) = Completion.limit Q A B := by
  let n := Fintype.card C
  have hS : (Completion.iter Q A B n).S = Q.reachFinset B := by
    simpa only [n, Rules.reachFinset] using Completion.iter_S Q A B n
  have hbounds := Completion.iter_le_canonical_components Q A B n
  apply Completion.ext
  · rw [Completion.iter_succ]
    change (Completion.iter Q A B n).S ∪ Q.G (Completion.iter Q A B n).S = _
    rw [hS]
    simpa only [Rules.reachFinset, Rules.stage] using (Q.stage_at_card_plateau B)
  · rw [Completion.iter_succ]
    change (Completion.iter Q A B n).Av ∪ A.available (Completion.iter Q A B n).S = _
    rw [hS]
    exact Finset.union_eq_right.mpr hbounds.2.1
  · rw [Completion.iter_succ]
    exact Completion.iter_Ev Q A B n
  · rw [Completion.iter_succ]
    change (Completion.iter Q A B n).Du ∪ (Completion.iter Q A B n).S = _
    rw [hS]
    exact Finset.union_eq_right.mpr hbounds.2.2.1
  · rw [Completion.iter_succ]
    change (Completion.iter Q A B n).Rq ∪ Q.requirements (Completion.iter Q A B n).S = _
    rw [hS]
    exact Finset.union_eq_right.mpr hbounds.2.2.2

theorem Completion.limit_fixed (Q : Rules C R) (A : AuditData C)
    (B : Finset C) :
    (Completion.limit Q A B).positive Q A = Completion.limit Q A B := by
  apply Completion.ext <;> simp only [Completion.positive, Completion.limit]
  · simpa only [Rules.reachFinset, Rules.stage] using (Q.stage_at_card_plateau B)
  · simp
  · simp
  · simp

theorem Completion.iter_le_fixed (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (D : Completion A)
    (hbase : (Completion.initial A B).Below D)
    (hfixed : D.positive Q A = D) (n : Nat) :
    (Completion.iter Q A B n).Below D := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
      rw [Completion.iter_succ, ← hfixed]
      exact Completion.positive_mono Q A ih

/-- D1-T5.1: the fixed point reached by `|C|+1` steps is least among
all completion fixed points above the initial state. -/
theorem Completion.limit_least_fixed (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (D : Completion A)
    (hbase : (Completion.initial A B).Below D)
    (hfixed : D.positive Q A = D) :
    (Completion.limit Q A B).Below D := by
  rw [← Completion.iter_card_saturated Q A B]
  exact Completion.iter_le_fixed Q A B D hbase hfixed _

theorem Completion.initial_below_limit (Q : Rules C R) (A : AuditData C)
    (B : Finset C) :
    (Completion.initial A B).Below (Completion.limit Q A B) := by
  have h := Completion.iter_le_canonical_components Q A B 0
  exact ⟨h.1, by simp [Completion.initial], by simp [Completion.initial],
    by simp [Completion.initial], by simp [Completion.initial]⟩

theorem Completion.iter_reachable (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (n : Nat) :
    Completion.Reachable Q A B (Completion.iter Q A B n) := by
  induction n with
  | zero => exact Completion.Reachable.initial
  | succ n ih =>
      rw [Completion.iter_succ]
      exact ih.positive

theorem Completion.limit_reachable (Q : Rules C R) (A : AuditData C)
    (B : Finset C) :
    Completion.Reachable Q A B (Completion.limit Q A B) := by
  rw [← Completion.iter_card_saturated]
  exact Completion.iter_reachable Q A B _

/-- Every finite set of available passing pairs can be accepted by
proof-bearing acceptance transitions, leaving other components fixed. -/
theorem Completion.accept_finite (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (D : Completion A)
    (hD : Completion.Reachable Q A B D)
    (F : Finset (C × C)) (hF : F ⊆ D.Av)
    (hpass : ∀ p ∈ F, A.Passes p.1 p.2) :
    ∃ E : Completion A, Completion.Reachable Q A B E ∧
      E.S = D.S ∧ E.Av = D.Av ∧ E.Ev = D.Ev ∪ F ∧
      E.Du = D.Du ∧ E.Rq = D.Rq := by
  induction F using Finset.induction_on with
  | empty =>
      refine ⟨D, hD, rfl, rfl, ?_, rfl, rfl⟩
      simp
  | @insert p F hp ih =>
      have hF' : F ⊆ D.Av := by
        intro q hq
        exact hF (Finset.mem_insert_of_mem hq)
      have hpass' : ∀ q ∈ F, A.Passes q.1 q.2 := by
        intro q hq
        exact hpass q (Finset.mem_insert_of_mem hq)
      obtain ⟨E, hE, hS, hAv, hEv, hDu, hRq⟩ := ih hF' hpass'
      let E' := E.accept A p.1 p.2 (by
        rw [hAv]
        exact hF (Finset.mem_insert_self _ _))
        (hpass p (Finset.mem_insert_self _ _))
      refine ⟨E', ?_, hS, hAv, ?_, hDu, hRq⟩
      · exact hE.accept p.1 p.2 _ _
      · change insert p E.Ev = D.Ev ∪ insert p F
        rw [hEv]
        ext q
        simp [Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm, or_comm]

/-- D1-T5.2: realized reachability is contained in declared reachability. -/
theorem Rules.reachPlus_subset_reach (Q : Rules C R) (B : Finset C) :
    Q.reachPlusFinset B ⊆ Q.reachFinset B := by
  have hstage : ∀ n, Q.stagePlus B n ⊆ Q.stage B n := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih =>
        simp only [Rules.stagePlus, Rules.stage]
        apply Finset.union_subset_union ih
        intro c hc
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
        apply Finset.mem_image.mpr
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have h := (Finset.mem_filter.mp hr).2
        exact (Finset.Subset.trans (Finset.subset_union_left) h).trans ih
  exact hstage (Fintype.card C)

theorem Rules.ReachPlus_subset_Reach (Q : Rules C R) (B : Finset C) :
    Q.ReachPlus B ⊆ Q.Reach B := by
  intro c hc
  rw [← Q.reachPlusFinset_eq_ReachPlus B] at hc
  rw [← Q.reachFinset_eq_Reach B]
  exact Q.reachPlus_subset_reach B hc

/-- D1-T5.2: every realized run inventory lies inside the declared
completion fixed-point inventory. -/
theorem Run.present_subset_completion_limit {O : Operational C R}
    {B : Finset C} (A : AuditData C)
    (ρ : Run O B (Contract.empty O)) (t : Nat) :
    O.present (ρ.states t) ⊆ (Completion.limit O.rules A B).S := by
  intro c hc
  have hp : c ∈ O.rules.ReachPlus B := ρ.soundness_empty t hc
  rw [← O.rules.reachPlusFinset_eq_ReachPlus B] at hp
  exact O.rules.reachPlus_subset_reach B hp

/-- D1-T5.2/CD-19: under any contract whose inputs lie in `Xext`, every
present capability lies in realized closure of the enlarged seed, hence in
the declared inventory of completion from that enlarged seed. -/
theorem Run.present_subset_supplied_completion_limit {O : Operational C R}
    {B : Finset C} {E : Contract O} (A : AuditData C)
    (ρ : Run O B E) (Xext : Finset C)
    (hE : ∀ t, E.input t ⊆ Xext) (t : Nat) :
    O.present (ρ.states t) ⊆ O.rules.reachPlusFinset (B ∪ Xext) ∧
    O.rules.reachPlusFinset (B ∪ Xext) ⊆
      (Completion.limit O.rules A (B ∪ Xext)).S := by
  constructor
  · intro c hc
    have hp : c ∈ O.rules.ReachPlus (B ∪ Xext) := ρ.soundness Xext hE t hc
    rw [← O.rules.reachPlusFinset_eq_ReachPlus (B ∪ Xext)] at hp
    exact hp
  · exact O.rules.reachPlus_subset_reach (B ∪ Xext)

theorem Run.present_subset_completion_limit_empty_corollary
    {O : Operational C R} {B : Finset C} (A : AuditData C)
    (ρ : Run O B (Contract.empty O)) (t : Nat) :
    O.present (ρ.states t) ⊆ (Completion.limit O.rules A B).S := by
  simpa using
    ((ρ.present_subset_supplied_completion_limit A ∅
      (by intro t; simp [Contract.empty]) t).1.trans
      (ρ.present_subset_supplied_completion_limit A ∅
      (by intro t; simp [Contract.empty]) t).2)

namespace T5ContractCounterexample

def rules : Rules (Fin 1) (Fin 0) where
  premises := Fin.elim0
  output := Fin.elim0
  realizer := Fin.elim0

def system : Operational (Fin 1) (Fin 0) where
  rules := rules
  lifetime := fun _ => 1
  lifetime_pos := by decide
  capacity := none
  exterior := {0}

def audit : AuditData (Fin 1) where
  level := fun _ => 0
  Aud := ∅
  Passes := fun _ _ => False

def policy : PositionalPolicy system where
  choose := fun _ => ∅
  admissible := by
    intro s
    constructor
    · exact Finset.empty_subset _
    · intro k hk
      simp [system] at hk

def supply : Contract system := Contract.constant system {0} (by decide)
def run : Run system ∅ supply := system.runOfPolicy ∅ supply policy

/-- The unqualified arbitrary-contract reading of D1-T5.2 is false:
exterior supply can make an unrecorded capability present. -/
theorem arbitrary_contract_not_below_declared_completion :
    (0 : Fin 1) ∈ system.present (run.states 1) ∧
      (0 : Fin 1) ∉ (Completion.limit rules audit ∅).S := by
  decide

end T5ContractCounterexample

end SelfCarried
