import TypedWhy.NormalForm.Task
namespace TypedWhy

/-- An explicit finite universal decision procedure; no classical oracle. -/
def finiteAllDecision {A : Type} (F : FiniteCarrier A) (P : A → Prop) [DecidablePred P] :
    Decidable (∀ a, P a) := by
  match searchFinite F (fun a => ¬ P a) with
  | .found a h => exact isFalse (fun all => h (all a))
  | .absent h =>
    exact isTrue (fun a => by by_cases hp : P a; exact hp; exact False.elim (h a hp))

instance (priority := 90) finiteForallDecision {n : Nat} (P : Fin n → Prop)
    [DecidablePred P] : Decidable (∀ x, P x) := finiteAllDecision (finCarrier n) P

instance finiteModelInhabitedDecision {m : Nat} (S : ModelScope (Fin m)) : Decidable S.Inhabited := by
  match searchFinite S.carrier (fun x => S.admitted x = true) with
  | .found x h => exact isTrue ⟨x,h⟩
  | .absent h => exact isFalse (by rintro ⟨x,hx⟩; exact h x hx)

instance finiteCoverageDecision {m : Nat} (S : ModelScope (Fin m)) (xs : List (Fin m)) :
    Decidable (Coverage (fun x => S.admitted x = true) xs) := by
  match checkCatalog S xs with
  | .complete h => exact isTrue h
  | .invalid x hx hf => exact isFalse (fun c => by have := c.sound x hx; simp_all)
  | .incomplete x hx hf => exact isFalse (fun c => hf (c.covers x hx))

instance hornModelDecision {n : Nat} (P : HornPackage n) (w : Valuation n) : Decidable (P.Models w) :=
  decidable_of_iff (hornModelBool P w = true) (hornModelBool_spec P w)

instance correctTargetDecision {n : Nat} {P : HornPackage n} (p : SubmittedProofs P) (a : Fin n) :
    Decidable (p.CorrectTarget a) := by
  cases h : p.entries[p.selected]? with
  | none => exact isFalse (by rintro ⟨d,hd,_⟩; rw [h] at hd; cases hd)
  | some d =>
    if he : d.fst = a then exact isTrue ⟨d,h,he⟩
    else
      exact isFalse (by
        rintro ⟨q,hq,ha⟩
        rw [h] at hq
        have eq : d = q := Option.some.inj hq
        exact he (congrArg Sigma.fst eq |>.trans ha))

instance finiteFactorsDecision {m : Nat} {B Y : Type} [DecidableEq B] [DecidableEq Y]
    (q : Fin m → B) (h : Fin m → Y) : Decidable (Factors q h) := by
  match findFactor (finCarrier m) q h with
  | .factor f hf => exact isTrue ⟨f,hf⟩
  | .split w => exact isFalse (split_excludes_factor w)

def finiteReachDecision {s : Nat} (G : RouteGraph (Fin s)) (F : FiniteRouteGraph G)
    (start : Fin s) (goal : Fin s → Bool) : Decidable (ReachableGoal G start (fun t => goal t = true)) := by
  match reachableGoalCheck G F (allEdges G) start goal with
  | .found t ht p _ => exact isTrue ⟨t,ht,⟨p⟩⟩
  | .excluded C no =>
    exact isFalse (by
      rintro ⟨t,ht,⟨p⟩⟩
      have inside := (C.exact t).mpr ⟨p,p.all_permitted⟩
      have := no t inside
      simp_all)

instance queryEligibleDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (QueryEligible T.models T.interpretation T.query T.allowed p.modelCatalog) :=
  decidable_of_iff ((checkQueryGates T.models T.interpretation T.query T.allowed p.modelCatalog).accepted = true)
    (queryGate_exact _)

instance evidenceSuppliedDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) (k : EvidenceKind) :
    Decidable (EvidenceSupplied T p k) := by
  cases k <;> unfold EvidenceSupplied <;> infer_instance

instance slotSupportedDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) (k : WhySlot) :
    Decidable (SlotSupported T p k) := by
  cases k with
  | scope => exact queryEligibleDecision T p
  | nonempty => exact finiteModelInhabitedDecision T.models
  | sourceFactor => exact finiteFactorsDecision T.maskedBase T.maskedExplanation
  | targetFactor => exact finiteFactorsDecision T.maskedExplanation T.maskedTarget
  | targetReach => exact finiteReachDecision T.graph T.finiteGraph T.start T.goal
  | evidence k => exact evidenceSuppliedDecision T p k
  | budget => unfold SlotSupported BudgetSupported; cases T.grade.budget <;> infer_instance

instance proofFieldDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (ProofFieldValid T p) := by
  unfold ProofFieldValid
  cases p.proof with
  | none => infer_instance
  | some d =>
    cases T.query with
    | atom a positive => cases positive <;> infer_instance
    | valueEq _ _ => infer_instance
    | readoutEq _ _ _ => infer_instance

def programRowsValidDecision {I O : Type} [DecidableEq I] [DecidableEq O]
    {E : ExecutionModel I O} [DecidableEq E.Trace]
    (F : FiniteCarrier I) (allowed : I → Bool) (target : I → Option O)
    (code : E.Code) (rows : List (RunRow E)) :
    Decidable (ProgramRowsValid allowed target code rows) := by
  letI : DecidablePred (RunRowValid allowed target code) :=
    fun r => runRowValidDecidable allowed target code r
  match searchList (fun r => ¬ RunRowValid allowed target code r) rows with
  | .found r hr bad => exact isFalse (fun h => bad (h.1 r hr))
  | .absent good =>
    match searchFinite F
        (fun x => allowed x = true ∧ ¬ ∃ r, r ∈ rows ∧ r.input = x) with
    | .found x hx => exact isFalse (fun h => hx.2 (h.2 x hx.1))
    | .absent cover =>
      exact isTrue ⟨
        (fun r hr => by
          by_cases h : RunRowValid allowed target code r
          · exact h
          · exact False.elim (good r hr h)),
        (fun x hx => by
          by_cases h : ∃ r, r ∈ rows ∧ r.input = x
          · exact h
          · exact False.elim (cover x ⟨hx, h⟩))⟩

instance programFieldDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (ProgramFieldValid T p) := by
  letI : DecidableEq T.execution.Trace := by
    change DecidableEq (List (ProgramEvent n))
    infer_instance
  unfold ProgramFieldValid
  cases p.program with
  | none => infer_instance
  | some code =>
    cases p.point with
    | none =>
      cases p.programRows with
      | none => infer_instance
      | some rows =>
        letI : Decidable (ProgramRowsValid T.models.admitted
            (T.query.eval T.interpretation) code rows) :=
          programRowsValidDecision T.models.carrier T.models.admitted
            (T.query.eval T.interpretation) code rows
        infer_instance
    | some row =>
      letI : Decidable (RunRowValid T.models.admitted
          (T.query.eval T.interpretation) code row) :=
        runRowValidDecidable T.models.admitted (T.query.eval T.interpretation) code row
      cases p.programRows with
      | none => infer_instance
      | some rows =>
        letI : Decidable (ProgramRowsValid T.models.admitted
            (T.query.eval T.interpretation) code rows) :=
          programRowsValidDecision T.models.carrier T.models.admitted
            (T.query.eval T.interpretation) code rows
        infer_instance

instance bridgeFieldDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (BridgeFieldValid T p) := by
  unfold BridgeFieldValid
  cases p.bridge with
  | none => infer_instance
  | some pair =>
    rcases pair with ⟨i, source⟩
    cases h : T.bridges[i]? with
    | none => exact isFalse (by simp [h])
    | some bridge =>
      simp only [h]
      infer_instance

instance occurrenceFieldDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (OccurrenceFieldValid T p) := by
  unfold OccurrenceFieldValid; cases p.occurrence <;> infer_instance

instance exclusionsDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (ExclusionsValid T p) := by unfold ExclusionsValid; infer_instance

instance rawValidDecision {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Decidable (RawValid T p) := by
  unfold RawValid SemanticBinding
  infer_instance

/-- Rejection carries the exact original packet and a refuted binding/evidence
predicate. The JSON frontend additionally identifies the first failed field. -/
structure BoundRejection {n m s o : Nat} (T : RawTask n m s o) where
  raw : RawPacket T
  invalid : ¬ RawValid T raw

def checkAttachment {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Except (BoundRejection T) {q : RawPacket T // RawValid T q} :=
  if h : RawValid T p then .ok ⟨p,h⟩ else .error ⟨p,h⟩

theorem attachment_exact {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    (∃ a, checkAttachment T p = .ok a) ↔ RawValid T p := by
  unfold checkAttachment
  by_cases h : RawValid T p <;> simp [h]

theorem TW_T4_binding {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (a : {q : RawPacket T // RawValid T q}) (h : checkAttachment T p = .ok a) :
    a.val = p ∧ SemanticBinding T p := by
  by_cases hv : RawValid T p
  · simp [checkAttachment, hv] at h
    subst a
    exact ⟨rfl, hv.1⟩
  · simp [checkAttachment, hv] at h

end TypedWhy
