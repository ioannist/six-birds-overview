import TypedWhy.Scope
import TypedWhy.FiniteSearch
namespace TypedWhy
universe u

/-- Computed complete admitted list, not a submitted complete flag. -/
def admittedModels {M : Type u} (S : ModelScope M) : List M :=
  S.carrier.elements.filter S.admitted

theorem admittedModels_spec {M : Type u} (S : ModelScope M) (m : M) :
    m ∈ admittedModels S ↔ S.admitted m = true := by
  simp [admittedModels, S.carrier.mem_elements m]

def admittedModels_coverage {M : Type u} (S : ModelScope M) :
    Coverage (fun m => S.admitted m = true) (admittedModels S) where
  sound := fun m h => (admittedModels_spec S m).mp h
  covers := fun m h => (admittedModels_spec S m).mpr h

theorem TW_T0_coverage {M : Type u} {P Q : M → Prop} {xs : List M}
    (c : Coverage P xs) :
    (∀ m, m ∈ xs → Q m) ↔ ∀ m, P m → Q m := by
  constructor
  · intro h m hm; exact h m (c.covers m hm)
  · intro h m hm; exact h m (c.sound m hm)

inductive CatalogResult {M : Type u} (S : ModelScope M) (xs : List M) : Type u where
  | complete (coverage : Coverage (fun m => S.admitted m = true) xs)
  | invalid (m : M) (member : m ∈ xs) (inadmissible : S.admitted m = false)
  | incomplete (m : M) (admissible : S.admitted m = true) (missing : m ∉ xs)

def checkCatalog {M : Type u} (S : ModelScope M) (xs : List M) : CatalogResult S xs := by
  letI : DecidableEq M := S.carrier.decEq
  match searchList (fun m => S.admitted m = false) xs with
  | .found m hm hf => exact .invalid m hm hf
  | .absent hv =>
    match searchFinite S.carrier (fun m => S.admitted m = true ∧ m ∉ xs) with
    | .found m h => exact .incomplete m h.1 h.2
    | .absent hc =>
      exact .complete {
        sound := fun m hm => by
          have h := hv m hm
          cases e : S.admitted m <;> simp_all
        covers := fun m hm => by
          by_cases h : m ∈ xs
          · exact h
          · exact False.elim (hc m ⟨hm,h⟩) }
end TypedWhy
