import TypedWhy.Horn.Checker
namespace TypedWhy

/-- An already parsed positive witness packet. The executable frontend checks
all numeric tokens, sources, backward references and the entire suffix before
constructing these proof terms. This type has no modal-status field. -/
structure SubmittedProofs {n : Nat} (P : HornPackage n) where
  entries : List (Sigma (fun a : Fin n => HornProof P a))
  selected : Nat

/-- Terminal source per log entry differs from full tree use. -/
def HornProof.lastSource {n : Nat} {P : HornPackage n} (seeds : Fin n → SourceRef)
    {a : Fin n} : HornProof P a → SourceRef
  | .seed x _ => seeds x
  | .step r _ _ => r.source

/-- Ordered tree expansion retains repeated premise occurrences. -/
noncomputable def HornProof.treeSources {n : Nat} {P : HornPackage n} (seeds : Fin n → SourceRef)
    {a : Fin n} (d : HornProof P a) : List SourceRef := by
  induction d with
  | seed x _ => exact [seeds x]
  | step r _ children ih =>
    exact r.premises.attach.flatMap (fun a => ih a.val a.property) ++ [r.source]

def SubmittedProofs.logSources {n : Nat} {P : HornPackage n} (seeds : Fin n → SourceRef)
    (p : SubmittedProofs P) : List SourceRef :=
  p.entries.map (fun d => d.snd.lastSource seeds)

def selectedSubmittedProof {n : Nat} {P : HornPackage n}
    (p : SubmittedProofs P) (a : Fin n) : Option (HornProof P a) := do
  let d ← p.entries[p.selected]?
  if h : d.fst = a then some (h ▸ d.snd) else none

def SubmittedProofs.CorrectTarget {n : Nat} {P : HornPackage n}
    (p : SubmittedProofs P) (a : Fin n) : Prop :=
  ∃ d, p.entries[p.selected]? = some d ∧ d.fst = a

theorem selected_proof_exact {n : Nat} {P : HornPackage n}
    (p : SubmittedProofs P) (a : Fin n) :
    (∃ d, selectedSubmittedProof p a = some d) ↔ p.CorrectTarget a := by
  unfold selectedSubmittedProof SubmittedProofs.CorrectTarget
  cases h : p.entries[p.selected]? with
  | none => simp [h]
  | some d =>
    by_cases he : d.fst = a <;> simp [h,he]

/-- Semantic soundness needs an actual interpretation of the theory models. -/
theorem submitted_derivation_forces {n m : Nat} {P : HornPackage n}
    (S : ModelScope (Fin m)) (valuation : Fin m → Valuation n) (a : Fin n)
    (modelBridge : ∀ w, S.admitted w = true → P.Models (valuation w))
    (p : SubmittedProofs P) (h : p.CorrectTarget a) :
    Forced S (fun w => valuation w a) := by
  obtain ⟨d,hd⟩ := (selected_proof_exact p a).mpr h
  intro w hw
  exact hornProof_sound d (valuation w) (modelBridge w hw)

/-- The Phase-1 checker supplies a true derivation, not a guessed proof grade. -/
def parsedProofFromCheck {n : Nat} (P : HornPackage n) (lines : List (ProofLine P))
    (a : Fin n) (h : proofCheck P lines a = true) : HornProof P a := by
  cases he : checkProofLines lines (emptyInventory P) with
  | none => simp [proofCheck,he] at h
  | some I => exact I.derives a (by simpa [proofCheck,he] using h)

end TypedWhy
