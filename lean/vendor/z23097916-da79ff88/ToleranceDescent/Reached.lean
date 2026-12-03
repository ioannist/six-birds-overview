import ToleranceDescent.FiniteSearch

namespace ToleranceDescent

variable {X Q R : Type}

/-- The canonical reached subtype inherits equality from its ambient labels.
The upstream `ImageOf` is a definition rather than an abbreviation, so expose
this instance explicitly for finite search. -/
instance reachedDecidableEq (q : X → Q) [DecidableEq Q] :
    DecidableEq (Reached q) := by
  unfold Reached SixBirdsIII.ImageOf
  infer_instance

/-- Equality of reached points is exactly equality of their ambient labels. -/
theorem reachedMap_eq_iff (q : X → Q) (x y : X) :
    reachedMap q x = reachedMap q y ↔ q x = q y := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem reached_surjective (q : X → Q) (c : Reached q) :
    ∃ x, reachedMap q x = c := by
  rcases c.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

/-- A computable cover of the reached image. Repetitions are harmless: no ghost
labels occur, and later searches do not charge this list as quotient width. -/
def reachedCover (P : FiniteCenterPackage X Q R) : List (Reached P.q) :=
  P.source.elements.map (reachedMap P.q)

theorem reachedCover_complete (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) : c ∈ reachedCover P := by
  rcases reached_surjective P.q c with ⟨x, hx⟩
  exact List.mem_map.mpr ⟨x, P.source.complete x, hx⟩

/-- Keep the last occurrence of each value, an explicit presentation policy. -/
def distinctList {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then distinctList xs else a :: distinctList xs

theorem mem_distinctList {A : Type} [DecidableEq A] (xs : List A) (v : A) :
    v ∈ distinctList xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [distinctList]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · rw [distinctList, if_pos ha, ih]
      constructor
      · intro hv
        exact List.mem_cons.mpr (Or.inr hv)
      · intro hv
        rcases List.mem_cons.mp hv with hv | hv
        · subst v
          exact ha
        · exact hv
    · simp only [distinctList, if_neg ha, List.mem_cons, ih]

theorem distinctList_nodup {A : Type} [DecidableEq A] (xs : List A) :
    (distinctList xs).Nodup := by
  induction xs with
  | nil => simp [distinctList]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa only [distinctList, if_pos ha] using ih
    · have hn : a ∉ distinctList xs := by
        intro hm
        exact ha ((mem_distinctList xs a).1 hm)
      simpa only [distinctList, if_neg ha, List.nodup_cons] using And.intro hn ih

/-- Actual duplicate-free reached enumeration, derived from q and source data. -/
def reachedEnumeration (P : FiniteCenterPackage X Q R) [DecidableEq Q] :
    FiniteEnumeration (Reached P.q) := by
  exact
    { elements := distinctList (reachedCover P)
      nodup := distinctList_nodup (reachedCover P)
      complete := fun c =>
        (mem_distinctList (reachedCover P) c).2 (reachedCover_complete P c) }

/-- The image set of one reached source fiber. -/
def FiberOutput (P : FiniteCenterPackage X Q R) (c : Reached P.q)
    (y : R) : Prop :=
  ∃ x, reachedMap P.q x = c ∧ P.h x = y

theorem fiberOutput_nonempty (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) : ∃ y, FiberOutput P c y := by
  rcases reached_surjective P.q c with ⟨x, hx⟩
  exact ⟨P.h x, x, hx, rfl⟩

/-- Representative obtained by finite search, not by Classical.choose. -/
def reachedRepresentative (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (c : Reached P.q) : {x : X // reachedMap P.q x = c} := by
  let p : X → Prop := fun x => P.q x = c.val
  have hex : ∃ x, x ∈ P.source.elements ∧ p x := by
    rcases c.property with ⟨x, hx⟩
    exact ⟨x, P.source.complete x, hx⟩
  let a := selectListed p P.source.elements hex
  exact ⟨a.val, Subtype.ext a.property.2⟩

/-- Deduplicating is optional for proof search; this list is the exact fiber. -/
def fiberSourceList (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (c : Reached P.q) : List X :=
  P.source.elements.filter (fun x => decide (P.q x = c.val))

theorem mem_fiberSourceList_iff (P : FiniteCenterPackage X Q R)
    [DecidableEq Q] (c : Reached P.q) (x : X) :
    x ∈ fiberSourceList P c ↔ reachedMap P.q x = c := by
  constructor
  · intro hx
    have he : P.q x = c.val := by
      simpa using (List.mem_filter.mp hx).2
    exact Subtype.ext he
  · intro hx
    apply List.mem_filter.mpr
    exact ⟨P.source.complete x, by simpa using congrArg Subtype.val hx⟩

/-- No ambient inhabitant of Q or R is needed if X is empty. -/
def emptyReachedElim (q : X → Q) (empty : X → False)
    (c : Reached q) : False := by
  rcases c.property with ⟨x, _⟩
  exact empty x

def emptyReachedFactor (q : X → Q) (empty : X → False) : Reached q → R :=
  fun c => False.elim (emptyReachedElim q empty c)

theorem emptyReachedFactor_unique (q : X → Q) (empty : X → False)
    (phi psi : Reached q → R) : phi = psi := by
  funext c
  exact False.elim (emptyReachedElim q empty c)

end ToleranceDescent
