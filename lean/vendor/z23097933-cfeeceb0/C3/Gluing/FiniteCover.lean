import C3.Boundary.Views

/-! Coordinate gluing constructs an assignment. Membership in a constrained
network carrier is a separate predicate, not an overlap axiom. -/
namespace C3.Gluing
structure Cover (n p : Nat) where
  coords : Fin p → Finset (Fin n)
  owner : Fin n → Fin p
  covered : ∀ j, j ∈ coords (owner j)

abbrev Section {n p} (c : Cover n p) := (i : Fin p) → {j // j ∈ c.coords i} → Nat
abbrev Assignment (n : Nat) := Fin n → Nat

def restrict {n p} (c : Cover n p) (x : Assignment n) : Section c := fun _ j => x j.val

def Compatible {n p} (c : Cover n p) (a : Section c) : Prop :=
  ∀ i k j (hi : j ∈ c.coords i) (hk : j ∈ c.coords k), a i ⟨j,hi⟩ = a k ⟨j,hk⟩

def glue {n p} (c : Cover n p) (a : Section c) : Assignment n :=
  fun j => a (c.owner j) ⟨j,c.covered j⟩

theorem C3_T2_restrict_compatible {n p} (c : Cover n p) (x : Assignment n) :
    Compatible c (restrict c x) := by intro i k j hi hk; rfl

theorem C3_T2_glue_restrict {n p} (c : Cover n p) (x : Assignment n) :
    glue c (restrict c x) = x := rfl

theorem C3_T2_restrict_glue {n p} (c : Cover n p) (a : Section c)
    (h : Compatible c a) : restrict c (glue c a) = a := by
  funext i j
  exact h (c.owner j.val) i j.val (c.covered j.val) j.property

theorem C3_T2_unique_assignment {n p} (c : Cover n p) (a : Section c)
    (h : Compatible c a) : ∃! x, restrict c x = a := by
  refine ⟨glue c a,C3_T2_restrict_glue c a h,?_⟩
  intro x hx
  have he := congrArg (glue c) hx
  simpa only [C3_T2_glue_restrict] using he

theorem C3_T2_compatible_iff_glues {n p} (c : Cover n p) (a : Section c) :
    Compatible c a ↔ ∃ x, restrict c x = a := by
  constructor
  · intro h; exact ⟨glue c a,C3_T2_restrict_glue c a h⟩
  · rintro ⟨x,rfl⟩; exact C3_T2_restrict_compatible c x

/-- Actual mediating map for a cone of local coordinate maps. -/
def mediate {n p} {T : Type} (c : Cover n p) (a : T → Section c) : T → Assignment n :=
  fun t => glue c (a t)

theorem C3_T2_mediating_map {n p} {T : Type} (c : Cover n p)
    (a : T → Section c) (h : ∀t,Compatible c (a t)) :
    (∀t, restrict c (mediate c a t)=a t) ∧
    ∀ f:T→Assignment n,(∀t,restrict c (f t)=a t) → f=mediate c a := by
  constructor
  · intro t; exact C3_T2_restrict_glue c (a t) (h t)
  · intro f hf; funext t
    have he:=congrArg (glue c) (hf t)
    simpa [mediate,C3_T2_glue_restrict] using he

theorem C3_T2_global_gate {n p} (c : Cover n p) (P : Assignment n → Prop)
    (a : Section c) (h : Compatible c a) :
    (∃ x : {x // P x}, restrict c x.val=a) ↔ P (glue c a) := by
  constructor
  · rintro ⟨x,hx⟩
    have he := (C3_T2_unique_assignment c a h).unique hx (C3_T2_restrict_glue c a h)
    simpa [he] using x.property
  · intro hp; exact ⟨⟨glue c a,hp⟩,C3_T2_restrict_glue c a h⟩

theorem C3_T2_bounds {n p} (c : Cover n p) (radix : Fin n → Nat) (a : Section c)
    (h : ∀i j,a i j < radix j.val) : ∀j,glue c a j < radix j := by
  intro j; exact h (c.owner j) ⟨j,c.covered j⟩

/-- Concrete cover: all 44 occurrences use the original nineteen field indices. -/
def auditCover : Cover 19 5 where
  coords := fun i => (C3.Boundary.Views.columns i).toFinset
  owner := fun j => (C3.Boundary.Views.origin j).1
  covered := by decide

theorem C3_T2_no_opaque_global_patch :
    ∀i:Fin 5,∃j:Fin 19,j∉auditCover.coords i := by decide

end C3.Gluing
