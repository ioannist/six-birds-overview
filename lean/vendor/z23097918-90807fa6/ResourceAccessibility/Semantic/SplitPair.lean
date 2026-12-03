import ResourceAccessibility.Semantic.Factorization

namespace ResourceAccessibility.Semantic

/-- Fiber constancy is exactly absence of a split pair. -/
theorem fiberConstant_iff_not_hasSplitPair {X Q Y : Type}
    (p : DescentProblem X Q Y) : FiberConstant p ↔ ¬ HasSplitPair p := by
  classical
  constructor
  · intro hconstant hsplit
    rcases hsplit with ⟨x, x', hq, hneq⟩
    exact hneq (hconstant x x' hq)
  · intro hno x x' hq
    by_contra hneq
    exact hno ⟨x, x', hq, hneq⟩

/-- Reached factorization is exactly absence of a split pair. -/
theorem factors_iff_not_hasSplitPair {X Q Y : Type}
    (p : DescentProblem X Q Y) : Factors p ↔ ¬ HasSplitPair p := by
  exact (factors_iff_fiberConstant p).trans (fiberConstant_iff_not_hasSplitPair p)

/-- An explicit split pair refutes every public factor. -/
theorem not_factors_of_splitPair {X Q Y : Type}
    (p : DescentProblem X Q Y) {x x' : X} (h : SplitPair p x x') : ¬ Factors p := by
  intro hf
  exact (factors_iff_not_hasSplitPair p).1 hf ⟨x, x', h⟩

/-- Scan one fixed source state against a finite list. -/
def scanAgainst {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (x : X) : List X → Option (X × X)
  | [] => none
  | y :: ys =>
      if p.publicLens x = p.publicLens y then
        if p.target x = p.target y then scanAgainst p x ys else some (x, y)
      else scanAgainst p x ys

/-- Scan every enumerated source state against the full enumeration. -/
def scanSources {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (full : List X) : List X → Option (X × X)
  | [] => none
  | x :: xs =>
      match scanAgainst p x full with
      | some pair => some pair
      | none => scanSources p full xs

/-- Executable split-pair search on a complete finite enumeration. -/
def findSplitPair? {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (e : FiniteEnumeration X) : Option (X × X) :=
  scanSources p e.elems e.elems

/-- Every pair returned by the inner scan is a genuine split pair. -/
theorem scanAgainst_sound {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (x : X) : ∀ (xs : List X) {a b : X},
    scanAgainst p x xs = some (a, b) → SplitPair p a b := by
  intro xs
  induction xs with
  | nil => simp [scanAgainst]
  | cons y ys ih =>
      intro a b hResult
      by_cases hPublic : p.publicLens x = p.publicLens y
      · by_cases hTarget : p.target x = p.target y
        · simp [scanAgainst, hPublic, hTarget] at hResult
          exact ih hResult
        · have hPair : (x, y) = (a, b) := by
            simpa [scanAgainst, hPublic, hTarget] using hResult
          cases hPair
          exact ⟨hPublic, hTarget⟩
      · simp [scanAgainst, hPublic] at hResult
        exact ih hResult

/-- If the inner scan returns no pair, none of its listed candidates splits
the fixed source state. -/
theorem scanAgainst_none {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (x : X) : ∀ (xs : List X),
    scanAgainst p x xs = none →
      ∀ y, y ∈ xs → ¬ SplitPair p x y := by
  intro xs
  induction xs with
  | nil => simp
  | cons z zs ih =>
      intro hNone y hMem hSplit
      by_cases hPublic : p.publicLens x = p.publicLens z
      · by_cases hTarget : p.target x = p.target z
        · have hTail : scanAgainst p x zs = none := by
            simpa [scanAgainst, hPublic, hTarget] using hNone
          rcases List.mem_cons.mp hMem with rfl | hMemTail
          · exact hSplit.2 hTarget
          · exact ih hTail y hMemTail hSplit
        · simp [scanAgainst, hPublic, hTarget] at hNone
      · have hTail : scanAgainst p x zs = none := by
          simpa [scanAgainst, hPublic] using hNone
        rcases List.mem_cons.mp hMem with rfl | hMemTail
        · exact hPublic hSplit.1
        · exact ih hTail y hMemTail hSplit

/-- Every pair returned by the outer scan is genuine. -/
theorem scanSources_sound {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (full : List X) : ∀ (xs : List X) {a b : X},
    scanSources p full xs = some (a, b) → SplitPair p a b := by
  intro xs
  induction xs with
  | nil => simp [scanSources]
  | cons x tail ih =>
      intro a b hResult
      cases hScan : scanAgainst p x full with
      | none =>
          simp [scanSources, hScan] at hResult
          exact ih hResult
      | some pair =>
          have hPair : pair = (a, b) := by
            simpa [scanSources, hScan] using hResult
          cases hPair
          exact scanAgainst_sound p x full hScan

/-- If the outer scan returns no pair, no listed first component splits any
member of the full comparison list. -/
theorem scanSources_none {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (full : List X) : ∀ (xs : List X),
    scanSources p full xs = none →
      ∀ x, x ∈ xs → ∀ y, y ∈ full → ¬ SplitPair p x y := by
  intro xs
  induction xs with
  | nil => simp
  | cons z zs ih =>
      intro hNone x hMem y hFull hSplit
      cases hScan : scanAgainst p z full with
      | some pair => simp [scanSources, hScan] at hNone
      | none =>
          have hTail : scanSources p full zs = none := by
            simpa [scanSources, hScan] using hNone
          rcases List.mem_cons.mp hMem with rfl | hMemTail
          · exact scanAgainst_none p x full hScan y hFull hSplit
          · exact ih hTail x hMemTail y hFull hSplit

/-- The executable finite scanner is sound. -/
theorem findSplitPair?_sound {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (e : FiniteEnumeration X) {a b : X}
    (h : findSplitPair? p e = some (a, b)) : SplitPair p a b :=
  scanSources_sound p e.elems e.elems h

/-- The executable finite scanner is complete on its declared enumeration. -/
theorem findSplitPair?_complete {X Q Y : Type} [DecidableEq Q] [DecidableEq Y]
    (p : DescentProblem X Q Y) (e : FiniteEnumeration X)
    (h : HasSplitPair p) : ∃ a b, findSplitPair? p e = some (a, b) := by
  rcases h with ⟨x, y, hSplit⟩
  cases hScan : findSplitPair? p e with
  | some pair =>
      rcases pair with ⟨a, b⟩
      exact ⟨a, b, rfl⟩
  | none =>
      exact False.elim
        (scanSources_none p e.elems e.elems hScan x (e.complete x)
          y (e.complete y) hSplit)

/-- RGA-T1: factorization, fiber constancy, and absence of split pairs form one
reached semantic normal form. -/
theorem RGA_T1_reached_semantic_factorization_normal_form {X Q Y : Type}
    (p : DescentProblem X Q Y) :
    Factors p ↔ FiberConstant p ∧ ¬ HasSplitPair p := by
  constructor
  · intro h
    exact ⟨(factors_iff_fiberConstant p).1 h, (factors_iff_not_hasSplitPair p).1 h⟩
  · rintro ⟨hconstant, _⟩
    exact (factors_iff_fiberConstant p).2 hconstant

end ResourceAccessibility.Semantic
