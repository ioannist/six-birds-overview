import B2.System

/-! B2-T1. Constructive reached-image descent for all partial commands and reads.
P01 supplies the factorization/uniqueness argument, P03 the quotient discipline,
P14 the Option-valued congruence. This file specializes them, constructs the
finite decision procedure, and does not assume a section or use Classical.choose. -/
namespace B2
namespace Induction

variable {σ : Signature} {X : Type} {k : Nat}

abbrev Image (q : X → Fin k) := {y : Fin k // ∃ x, q x = y}

def lift (q : X → Fin k) (x : X) : Image q := ⟨q x, x, rfl⟩

def select (E : FiniteCarrier X) (q : X → Fin k) (y : Image q) :
    {x : X // q x = y.val} :=
  match search (fun x => q x = y.val) E.elements with
  | .found x _ hx => ⟨x, hx⟩
  | .absent hn => False.elim (by
      obtain ⟨x, hx⟩ := y.property
      exact hn x (E.complete x) hx)

def representative (E : FiniteCarrier X) (q : X → Fin k) (y : Image q) : X :=
  (select E q y).val

theorem representative_spec (E : FiniteCarrier X) (q : X → Fin k) (y : Image q) :
    q (representative E q y) = y.val := (select E q y).property

/-- Complete finite listing; repetitions are allowed and explicitly documented.
Phase 2's serializer chooses its own canonical distinct index list. -/
def imageElements (E : FiniteCarrier X) (q : X → Fin k) : List (Image q) :=
  E.elements.map (lift q)

theorem imageElements_complete (E : FiniteCarrier X) (q : X → Fin k) (y : Image q) :
    y ∈ imageElements E q := by
  obtain ⟨x, hx⟩ := y.property
  exact List.mem_map.mpr ⟨x, E.complete x, Subtype.ext hx⟩

structure Gates (S : System σ X) (q : X → Fin k) : Prop where
  operation : ∀ a x y, q x = q y → (S.step a x).map q = (S.step a y).map q
  observation : ∀ i x y, q x = q y → S.read i x = S.read i y

/-- The operational output, not a metadata record saying that descent exists. -/
structure Descended (S : System σ X) (q : X → Fin k) where
  system : System σ (Image q)
  step_commutes : ∀ a x, system.step a (lift q x) = (S.step a x).map (lift q)
  read_commutes : ∀ i x, system.read i (lift q x) = S.read i x

private theorem map_lift_eq (q : X → Fin k) (u v : Option X)
    (h : u.map q = v.map q) : u.map (lift q) = v.map (lift q) := by
  cases u with
  | none => cases v <;> simp_all
  | some x =>
    cases v with
    | none => simp at h
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      exact Subtype.ext h

private theorem map_lift_val (q : X → Fin k) (u : Option X) :
    (u.map (lift q)).map Subtype.val = u.map q := by cases u <;> rfl

def construct (E : FiniteCarrier X) (S : System σ X) (q : X → Fin k)
    (h : Gates S q) : Descended S q where
  system := {
    step := fun a y => (S.step a (representative E q y)).map (lift q)
    read := fun i y => S.read i (representative E q y)
  }
  step_commutes := by
    intro a x
    exact map_lift_eq q _ _
      (h.operation a _ x (representative_spec E q (lift q x)))
  read_commutes := by
    intro i x
    exact h.observation i _ x (representative_spec E q (lift q x))

theorem descended_gates (S : System σ X) (q : X → Fin k)
    (D : Descended S q) : Gates S q := by
  constructor
  · intro a x y hxy
    have he : lift q x = lift q y := Subtype.ext hxy
    have hp : (S.step a x).map (lift q) = (S.step a y).map (lift q) :=
      (D.step_commutes a x).symm.trans
        ((congrArg (D.system.step a) he).trans (D.step_commutes a y))
    have hh := congrArg (fun u : Option (Image q) => u.map Subtype.val) hp
    simpa only [map_lift_val] using hh
  · intro i x y hxy
    have he : lift q x = lift q y := Subtype.ext hxy
    exact (D.read_commutes i x).symm.trans
      ((congrArg (D.system.read i) he).trans (D.read_commutes i y))

theorem B2_T1_exists (E : FiniteCarrier X) (S : System σ X) (q : X → Fin k) :
    Nonempty (Descended S q) ↔ Gates S q := by
  constructor
  · rintro ⟨D⟩; exact descended_gates S q D
  · intro h; exact ⟨construct E S q h⟩

theorem B2_T1_unique (S : System σ X) (q : X → Fin k)
    (D E : Descended S q) :
    D.system.step = E.system.step ∧ D.system.read = E.system.read := by
  constructor
  · funext a y
    obtain ⟨x, hx⟩ := y.property
    have he : lift q x = y := Subtype.ext hx
    rw [← he, D.step_commutes, E.step_commutes]
  · funext i y
    obtain ⟨x, hx⟩ := y.property
    have he : lift q x = y := Subtype.ext hx
    rw [← he, D.read_commutes, E.read_commutes]

theorem gates_domain (S : System σ X) (q : X → Fin k) (h : Gates S q)
    (a : σ.Command) (x y : X) (he : q x = q y) :
    S.step a x = none ↔ S.step a y = none := by
  have hp := h.operation a x y he
  cases hx : S.step a x <;> cases hy : S.step a y <;> simp_all

inductive Check (σ : Signature) (X : Type) where
  | operation (command : σ.Command) (left right : X)
  | observation (readout : σ.Observation) (left right : X)

def Bad (S : System σ X) (q : X → Fin k) : Check σ X → Prop
  | .operation a x y => q x = q y ∧ (S.step a x).map q ≠ (S.step a y).map q
  | .observation i x y => q x = q y ∧ S.read i x ≠ S.read i y

instance (S : System σ X) (q : X → Fin k) : DecidablePred (Bad S q) := by
  intro c
  cases c <;> unfold Bad <;> infer_instance

def checks (σ : Signature) (E : FiniteCarrier X) : List (Check σ X) :=
  ((List.finRange σ.commands).flatMap fun a => E.elements.flatMap fun x =>
      E.elements.map fun y => Check.operation a x y) ++
  ((List.finRange σ.observations).flatMap fun i => E.elements.flatMap fun x =>
      E.elements.map fun y => Check.observation i x y)

theorem checks_complete (E : FiniteCarrier X) (c : Check σ X) :
    c ∈ checks σ E := by
  cases c with
  | operation a x y =>
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨a, by simp, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x, E.complete x, ?_⟩
    exact List.mem_map.mpr ⟨y, E.complete y, rfl⟩
  | observation i x y =>
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x, E.complete x, ?_⟩
    exact List.mem_map.mpr ⟨y, E.complete y, rfl⟩

theorem gates_iff_no_bad (S : System σ X) (q : X → Fin k) :
    Gates S q ↔ ∀ c, ¬ Bad S q c := by
  constructor
  · intro h c hc
    cases c with
    | operation a x y => exact hc.2 (h.operation a x y hc.1)
    | observation i x y => exact hc.2 (h.observation i x y hc.1)
  · intro hn
    constructor
    · intro a x y hxy
      by_cases he : (S.step a x).map q = (S.step a y).map q
      · exact he
      · exact False.elim (hn (.operation a x y) ⟨hxy, he⟩)
    · intro i x y hxy
      by_cases he : S.read i x = S.read i y
      · exact he
      · exact False.elim (hn (.observation i x y) ⟨hxy, he⟩)

structure Obstruction (S : System σ X) (q : X → Fin k) where
  check : Check σ X
  bad : Bad S q check

theorem Obstruction.refutes {S : System σ X} {q : X → Fin k}
    (w : Obstruction S q) : ¬ Gates S q :=
  fun h => (gates_iff_no_bad S q).mp h w.check w.bad

inductive Result (S : System σ X) (q : X → Fin k) where
  | success (descended : Descended S q)
  | failure (obstruction : Obstruction S q)

/-- Actual exhaustive finite check, followed by first-representative construction. -/
def induce (E : FiniteCarrier X) (S : System σ X) (q : X → Fin k) : Result S q :=
  match search (Bad S q) (checks σ E) with
  | .found c _ h => .failure ⟨c, h⟩
  | .absent hn => .success (construct E S q
      ((gates_iff_no_bad S q).mpr (fun c => hn c (checks_complete E c))))

def Result.succeeded {S : System σ X} {q : X → Fin k} : Result S q → Bool
  | .success _ => true
  | .failure _ => false

theorem result_exact (S : System σ X) (q : X → Fin k) (r : Result S q) :
    r.succeeded = true ↔ Gates S q := by
  cases r with
  | success D => exact ⟨fun _ => descended_gates S q D, fun _ => rfl⟩
  | failure w =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (w.refutes h)

theorem B2_T1_induce (E : FiniteCarrier X) (S : System σ X) (q : X → Fin k) :
    (induce E S q).succeeded = true ↔ Gates S q := result_exact S q _

theorem B2_T1_failure (E : FiniteCarrier X) (S : System σ X) (q : X → Fin k) :
    (induce E S q).succeeded = false ↔ ¬ Gates S q := by
  have h := B2_T1_induce E S q
  cases he : (induce E S q).succeeded <;> simp_all

end Induction
end B2
