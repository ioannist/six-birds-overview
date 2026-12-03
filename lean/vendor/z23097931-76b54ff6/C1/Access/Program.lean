import C1.Access.Gateway

namespace C1.Access
open C1 Execution Mediation

inductive Program (α : Type) where
  | ret (a : α)
  | fail (f : BridgeFault)
  | ask (k : Key) (n : Nat) (positive : 0<n) (next : Fin n → Program α)

structure Result (α : Type) where
  value : Except BridgeFault α
  used : List Key
  records : List Record
  work : Nat

/-- Strict finite branching. Read refusals stop; already consumed resources stay
in the actual result. Every recursive branch is a supplied strict subtree. -/
def eval (ctx : Context) (allow : List Key) (tick : Nat) (p : Provider) :
    Program α → List Key → Result α
  | .ret a,u => ⟨.ok a,u,[],1⟩
  | .fail f,u => ⟨.error f,u,[],1⟩
  | .ask k n _ next,u =>
    let r:=read ctx allow k tick u n p
    match r.value with
    | .error f=>⟨.error f,r.used,[r.record],1+r.work⟩
    | .ok t=>if ht:t<n then
        let v:=eval ctx allow tick p (next ⟨t,ht⟩) r.used
        ⟨v.value,v.used,r.record::v.records,1+r.work+v.work⟩
      else ⟨.error (.node .invalidTicket),r.used,[r.record],1+r.work⟩

 theorem C1_T3_eval_replay (ctx : Context) (allow : List Key) (horizon : Nat)
    (p q : Provider) (h:ReleasedEq ctx allow horizon p q) (tick : Nat) (ht:tick≤horizon)
    (code : Program α) (used : List Key) :
    eval ctx allow tick p code used=eval ctx allow tick q code used := by
  induction code generalizing used with
  | ret a => rfl
  | fail f => rfl
  | ask k n hn next ih =>
    have hr:=C1_T3_read_replay ctx allow horizon p q h tick ht used k n
    simp only [eval,hr]
    split
    · rfl
    · split
      · rw [ih]
      · rfl

 theorem C1_T3_all_reads (ctx : Context) (allow : List Key) (tick : Nat) (p : Provider)
    (code : Program α) (used : List Key) :
    ∀ r∈(eval ctx allow tick p code used).records, Compliant allow r := by
  induction code generalizing used with
  | ret a => simp [eval]
  | fail f => simp [eval]
  | ask k n hn next ih =>
    have head:=C1_T3_read_compliant ctx allow k tick used n p
    simp only [eval]
    split
    · simpa using head
    · split
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with h | h
        · simpa [h] using head
        · exact ih _ _ r h
      · simpa using head

/-- A weighted row compiles to an admitted finite ask and actual interval
selection. Denominator one deliberately avoids a random-source consultation. -/
def sample [DecidableEq α] (key : Key) (r : Weighted.Row α) : Program α :=
  if hd:Weighted.total r.cells=1 then
    match Weighted.select r.cells 0 with
    | some a=>.ret a | none=>.fail (.node .invalidTicket)
  else .ask key (Weighted.total r.cells) r.positive (fun t=>
    match Weighted.select r.cells t.val with
    | some a=>.ret a | none=>.fail (.node .invalidTicket))

 theorem sample_no_fallback [DecidableEq α] (r : Weighted.Row α)
    (t : Fin (Weighted.total r.cells)) : ∃ a,Weighted.select r.cells t.val=some a :=
  (Weighted.select_defined _ _).mpr t.isLt
end C1.Access
