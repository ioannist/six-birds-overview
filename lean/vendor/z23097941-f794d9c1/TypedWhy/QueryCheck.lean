import TypedWhy.Language
import TypedWhy.Modal
namespace TypedWhy
universe u v

def parseQuery : List Nat → Except QueryIssue RawQuery
  | [0,a,0] => .ok (.atom a false)
  | [0,a,1] => .ok (.atom a true)
  | [1,o,w] => .ok (.valueEq o w)
  | [2,l,r] => .ok (.readoutEq l r)
  | _ => .error (.malformed "expected [0,atom,0|1], [1,observation,value], or [2,left,right]")

def encodeRawQuery : RawQuery → List Nat
  | .atom a p => [0,a,if p then 1 else 0]
  | .valueEq o w => [1,o,w]
  | .readoutEq l r => [2,l,r]

theorem parse_encodeRaw (r : RawQuery) : parseQuery (encodeRawQuery r) = .ok r := by
  cases r with
  | atom a p => cases p <;> rfl
  | valueEq o w => rfl
  | readoutEq l r => rfl

def eraseQuery {n : Nat} {O : Type v} {width : O → Nat} (F : FiniteCarrier O) :
    Query n O width → RawQuery
  | .atom a p => .atom a.val p
  | .valueEq o w => .valueEq (F.encode o).val w.val
  | .readoutEq l r _ => .readoutEq (F.encode l).val (F.encode r).val

structure TypedInput {n : Nat} {O : Type v} {width : O → Nat}
    (F : FiniteCarrier O) (raw : RawQuery) where
  query : Query n O width
  erases : eraseQuery F query = raw

/-- Index and finite-sort checking is executable and independent of model truth. -/
def typeQuery {n : Nat} {O : Type v} {width : O → Nat}
    (F : FiniteCarrier O) (raw : RawQuery) : Except QueryIssue (TypedInput (n:=n) (width:=width) F raw) := by
  cases raw with
  | atom a p =>
    if h : a < n then exact .ok ⟨.atom ⟨a,h⟩ p,rfl⟩
    else exact .error (.illTyped "atom index outside carrier")
  | valueEq o w =>
    if ho : o < F.size then
      let ob := F.decode ⟨o,ho⟩
      if hw : w < width ob then
        exact .ok ⟨.valueEq ob ⟨w,hw⟩,by simp [eraseQuery,ob,F.encode_decode]⟩
      else exact .error (.illTyped "value outside observation sort")
    else exact .error (.illTyped "unknown observation")
  | readoutEq l r =>
    if hl : l < F.size then
      if hr : r < F.size then
        let left := F.decode ⟨l,hl⟩
        let right := F.decode ⟨r,hr⟩
        if hs : width left = width right then
          exact .ok ⟨.readoutEq left right hs,by simp [eraseQuery,left,right,F.encode_decode]⟩
        else exact .error (.illTyped "different finite sorts")
      else exact .error (.illTyped "unknown right observation")
    else exact .error (.illTyped "unknown left observation")

/-- Every typed form is accepted by the range/sort checker when serialized. -/
theorem typeQuery_complete {n : Nat} {O : Type v} {width : O → Nat}
    (F : FiniteCarrier O) (q : Query n O width) :
    ∃ t : TypedInput (n:=n) (width:=width) F (eraseQuery F q),
      typeQuery (n:=n) (width:=width) F (eraseQuery F q) = .ok t := by
  cases q with
  | atom a positive => simp [eraseQuery,typeQuery,a.isLt]
  | valueEq o value =>
    simp [eraseQuery,typeQuery,(F.encode o).isLt,F.decode_encode,value.isLt]
  | readoutEq left right hs =>
    simp [eraseQuery,typeQuery,(F.encode left).isLt,(F.encode right).isLt,
      F.decode_encode,hs]

theorem typeQuery_exact {n : Nat} {O : Type v} {width : O → Nat}
    (F : FiniteCarrier O) (raw : RawQuery) :
    (∃ t, typeQuery (n:=n) (width:=width) F raw = .ok t) ↔
    ∃ q : Query n O width, eraseQuery F q = raw := by
  constructor
  · rintro ⟨t,_⟩; exact ⟨t.query,t.erases⟩
  · rintro ⟨q,h⟩; rw [← h]; exact typeQuery_complete F q

def QueryDefined {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width) : Prop :=
  ∀ m, S.admitted m = true → ∃ b, q.eval I m = some b

def QueryEligible {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width)
    (allowed : Bool) (xs : List M) : Prop :=
  allowed = true ∧ Coverage (fun m => S.admitted m = true) xs ∧ QueryDefined S I q

/-- Every rejection contains a concrete failing semantic gate. -/
inductive QueryGateResult {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width)
    (allowed : Bool) (xs : List M) : Type (max u v) where
  | outside (failure : allowed = false)
  | badEntry (m : M) (member : m ∈ xs) (failure : S.admitted m = false)
  | missing (m : M) (admitted : S.admitted m = true) (failure : m ∉ xs)
  | empty (permission : allowed = true)
      (coverage : Coverage (fun m => S.admitted m = true) xs)
      (noModels : ∀ m, S.admitted m = false)
  | undefined (m : M) (admitted : S.admitted m = true) (failure : q.eval I m = none)
  | ready (permission : allowed = true)
      (coverage : Coverage (fun m => S.admitted m = true) xs)
      (inhabited : S.Inhabited) (values : ReadyQuery S I q)
      (modal : ModalEvidence S values.truth)

/-- Outside the admitted family the truth completion is arbitrary and unused. -/
def queryTotalization {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (I : Interpretation M n O width) (q : Query n O width) (m : M) : Bool :=
  match q.eval I m with | some b => b | none => false

def checkQueryGates {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width)
    (allowed : Bool) (xs : List M) : QueryGateResult S I q allowed xs := by
  if ha : allowed = false then exact .outside ha
  else
    have hp : allowed = true := by cases h : allowed <;> simp_all
    match checkCatalog S xs with
    | .invalid m hm hf => exact .badEntry m hm hf
    | .incomplete m hm hf => exact .missing m hm hf
    | .complete coverage =>
      match searchFinite S.carrier (fun m => S.admitted m = true) with
      | .absent he => exact .empty hp coverage (fun m => by cases h : S.admitted m <;> simp_all)
      | .found m hm =>
        match searchFinite S.carrier (fun x => S.admitted x = true ∧ q.eval I x = none) with
        | .found x hx => exact .undefined x hx.1 hx.2
        | .absent hn =>
          let values : ReadyQuery S I q := {
            truth := queryTotalization I q
            agrees := by
              intro x hx
              cases he : q.eval I x with
              | none => exact False.elim (hn x ⟨hx,he⟩)
              | some b => simp [queryTotalization,he] }
          exact .ready hp coverage ⟨m,hm⟩ values (classifyModal S values.truth)

def QueryGateResult.accepted {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    {S : ModelScope M} {I : Interpretation M n O width} {q : Query n O width}
    {allowed : Bool} {xs : List M} : QueryGateResult S I q allowed xs → Bool
  | .empty _ _ _ => true
  | .ready _ _ _ _ _ => true
  | _ => false

theorem queryGate_exact {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    {S : ModelScope M} {I : Interpretation M n O width} {q : Query n O width}
    {allowed : Bool} {xs : List M} (r : QueryGateResult S I q allowed xs) :
    r.accepted = true ↔ QueryEligible S I q allowed xs := by
  cases r with
  | outside h => simp [QueryGateResult.accepted,QueryEligible,h]
  | badEntry m hm hf =>
    constructor
    · intro h; cases h
    · rintro ⟨_,cov,_⟩; have := cov.sound m hm; simp_all
  | missing m hm hf =>
    constructor
    · intro h; cases h
    · rintro ⟨_,cov,_⟩; exact False.elim (hf (cov.covers m hm))
  | empty hp cov he =>
    constructor
    · intro _
      refine ⟨hp,cov,?_⟩
      intro m hm; have := he m; simp_all
    · intro _; rfl
  | undefined m hm hf =>
    constructor
    · intro h; cases h
    · rintro ⟨_,_,defined⟩
      obtain ⟨b,hb⟩ := defined m hm
      rw [hf] at hb; cases hb
  | ready hp cov ne v modal =>
    exact ⟨fun _ => ⟨hp,cov,fun m hm => ⟨v.truth m,v.agrees m hm⟩⟩,fun _ => rfl⟩

/-- Primary Phase-1 scope theorem, preceded by the actual parser/type constructor. -/
theorem TW_T0_scope {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (S : ModelScope M) (I : Interpretation M n O width) (q : Query n O width)
    (allowed : Bool) (xs : List M) :
    (checkQueryGates S I q allowed xs).accepted = true ↔
      QueryEligible S I q allowed xs := queryGate_exact _

/-- A dependent sum keeps the successfully typed query and its exact raw binding. -/
def checkQuery {M : Type u} {n : Nat} {O : Type v} {width : O → Nat}
    (F : FiniteCarrier O) (S : ModelScope M) (I : Interpretation M n O width)
    (allowed : Query n O width → Bool) (xs : List M) (input : List Nat) :
    Except QueryIssue (Sigma fun raw => Sigma fun typed : TypedInput (n:=n) (width:=width) F raw =>
      QueryGateResult S I typed.query (allowed typed.query) xs) :=
  match parseQuery input with
  | .error e => .error e
  | .ok raw =>
    match typeQuery (n:=n) (width:=width) F raw with
    | .error e => .error e
    | .ok typed =>
      .ok ⟨raw, typed, checkQueryGates S I typed.query (allowed typed.query) xs⟩
end TypedWhy
