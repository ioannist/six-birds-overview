import TypedWhy.Models
namespace TypedWhy
universe u

/-- Executable finite search returns actual contingent witnesses. -/
def classifyModal {M : Type u} (S : ModelScope M) (truth : M → Bool) :
    ModalEvidence S truth := by
  match searchFinite S.carrier (fun m => S.admitted m = true) with
  | .absent he =>
    exact .noAdmittedModels (fun m => by cases h : S.admitted m <;> simp_all)
  | .found m hm =>
    match searchFinite S.carrier (fun n => S.admitted n = true ∧ truth n = true) with
    | .absent hn =>
      exact .impossible ⟨m,hm⟩ (by
        intro n hna
        cases h : truth n
        · rfl
        · exact False.elim (hn n ⟨hna,h⟩))
    | .found yes hy =>
      match searchFinite S.carrier (fun n => S.admitted n = true ∧ truth n = false) with
      | .found no hn => exact .contingent yes no hy.1 hn.1 hy.2 hn.2
      | .absent hn =>
        exact .forced ⟨m,hm⟩ (by
          intro n hna
          cases h : truth n
          · exact False.elim (hn n ⟨hna,h⟩)
          · rfl)

theorem forced_not_impossible {M : Type u} (S : ModelScope M) (p : M → Bool)
    (ne : S.Inhabited) (hf : Forced S p) : ¬ Impossible S p := by
  intro hi
  obtain ⟨m,hm⟩ := ne
  have h1 := hf m hm
  have h2 := hi m hm
  simp_all

theorem forced_not_contingent {M : Type u} (S : ModelScope M) (p : M → Bool)
    (hf : Forced S p) : ¬ Contingent S p := by
  rintro ⟨a,b,ha,hb,pa,pb⟩
  have := hf b hb
  simp_all

theorem impossible_not_contingent {M : Type u} (S : ModelScope M) (p : M → Bool)
    (hi : Impossible S p) : ¬ Contingent S p := by
  rintro ⟨a,b,ha,hb,pa,pb⟩
  have := hi a ha
  simp_all

/-- Exactly one disjunct; empty scopes are excluded explicitly. -/
theorem TW_T0_modal {M : Type u} (S : ModelScope M) (p : M → Bool)
    (ne : S.Inhabited) :
    (Forced S p ∧ ¬ Impossible S p ∧ ¬ Contingent S p) ∨
    (Impossible S p ∧ ¬ Forced S p ∧ ¬ Contingent S p) ∨
    (Contingent S p ∧ ¬ Forced S p ∧ ¬ Impossible S p) := by
  cases classifyModal S p with
  | noAdmittedModels he =>
    obtain ⟨m,hm⟩ := ne; have := he m; simp_all
  | forced _ h => exact Or.inl ⟨h, forced_not_impossible S p ne h,
      forced_not_contingent S p h⟩
  | impossible _ h => exact Or.inr (Or.inl ⟨h,
      fun hf => forced_not_impossible S p ne hf h,
      impossible_not_contingent S p h⟩)
  | contingent yes no ya na yt nt =>
    have h : Contingent S p := ⟨yes,no,ya,na,yt,nt⟩
    exact Or.inr (Or.inr ⟨h, fun hf => forced_not_contingent S p hf h,
      fun hi => impossible_not_contingent S p hi h⟩)
end TypedWhy
