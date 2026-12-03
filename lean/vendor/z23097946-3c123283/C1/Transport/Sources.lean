import C1.Receipt.History

/-! Source transport is a supplied bijection acting on permissions, releases,
used keys, code and provider routing. Replies and chronological times are fixed. -/
namespace C1.SourceTransport
open C1 Execution Access Mediation

variable (ρ : Key ≃ Key)

def source (s : Source) : Source := {s with key:=ρ s.key}
def context (c : Context) : Context := {c with sources:=c.sources.map (source ρ)}
def provider (p : Provider) : Provider := fun k t=>p (ρ.symm k) t

def query (q : Query) : Query := {q with key:=ρ q.key,used:=q.used.map ρ}
def record : Access.Record → Access.Record
  | .blocked k t d=>.blocked (ρ k) t d
  | .admitted q=>.admitted (query ρ q)

def result (r : Access.Result α) : Access.Result α :=
  {r with used:=r.used.map ρ,records:=r.records.map (record ρ)}

theorem key_mem (k : Key) (ks : List Key) : ρ k∈ks.map ρ ↔ k∈ks := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have h:=ρ.injective he
    simpa [h] using ha
  · intro h; exact ⟨k,h,rfl⟩

theorem resolve_map (k : Key) (ss : List Source) :
    resolve (ρ k) (ss.map (source ρ))=((resolve k ss).1.map (source ρ),(resolve k ss).2) := by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>
    by_cases h:s.key=k
    · simp [resolve,source,h]
    · have h':ρ s.key≠ρ k:=fun he=>h (ρ.injective he)
      simp [resolve,source,h,h',ih]

theorem C1_T5_gate_transport (c:Context) (k:Key) (t:Nat) (ks:List Key) (d:Nat) (p:Provider) :
    gate (context ρ c) (ρ k) t (ks.map ρ) d (provider ρ p)=query ρ (gate c k t ks d p) := by
  simp only [gate,context,resolve_map]
  cases hr:resolve k c.sources with
  | mk opt n=>
    cases opt with
    | none=>rfl
    | some s=>
      simp only [Option.map_some,source,provider,Equiv.symm_apply_apply]
      simp only [key_mem]
      split <;> simp_all [query]
      all_goals split <;> simp_all [query]
      all_goals split <;> simp_all [query]
      all_goals split <;> simp_all [query]
      all_goals split <;> simp_all [query,List.map_append]

theorem C1_T5_read_transport (c:Context) (allow:List Key) (k:Key)
    (t:Nat) (ks:List Key) (d:Nat) (p:Provider) :
    read (context ρ c) (allow.map ρ) (ρ k) t (ks.map ρ) d (provider ρ p)=
      let r:=read c allow k t ks d p
      {r with used:=r.used.map ρ,record:=record ρ r.record} := by
  simp only [Access.read,key_mem]
  split
  · rw [C1_T5_gate_transport]
    simp [query,record]
  · rfl

def program : Access.Program α → Access.Program α
  | .ret a=>.ret a
  | .fail f=>.fail f
  | .ask k n hn next=>.ask (ρ k) n hn (fun i=>program (next i))

theorem C1_T5_program_transport (c:Context) (allow:List Key) (t:Nat)
    (p:Provider) (code:Access.Program α) (ks:List Key) :
    Access.eval (context ρ c) (allow.map ρ) t (provider ρ p) (program ρ code) (ks.map ρ)=
      result ρ (Access.eval c allow t p code ks) := by
  induction code generalizing ks with
  | ret a=>rfl
  | fail f=>rfl
  | ask k n hn next ih=>
    simp only [program,Access.eval,C1_T5_read_transport]
    split
    · rfl
    · split
      · rw [ih]; rfl
      · rfl

theorem C1_T5_relative_native (history native:List Key) (k:Key) :
    (ρ k∈history.map ρ ∧ ρ k∉native.map ρ) ↔ (k∈history ∧ k∉native) := by
  simp [key_mem]

theorem C1_T5_ordered_append (a b:List Key) :
    (a++b).map ρ=a.map ρ++b.map ρ := List.map_append

theorem transported_query_value (q:Query) :
    (query ρ q).answer=q.answer ∧ (query ρ q).tick=q.tick ∧
    (query ρ q).checks=q.checks := ⟨rfl,rfl,rfl⟩

/-- Concrete nonidentity renaming is an actual involution, not an equality of
source laws guessed from names. -/
def concrete : Key ≃ Key := Equiv.swap ⟨2,0,1⟩ ⟨12,0,2⟩

theorem concrete_swaps : concrete ⟨2,0,1⟩=⟨12,0,2⟩ ∧ concrete ⟨12,0,2⟩=⟨2,0,1⟩ := by
  simp [concrete]

end C1.SourceTransport
