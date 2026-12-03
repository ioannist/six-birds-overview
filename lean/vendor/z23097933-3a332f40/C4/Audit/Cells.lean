import C4.History.Core

/-! First-occurrence merge of explicitly covered cells. It neither invents
missing values nor deduplicates distinct occurrences with equal payloads. -/
namespace C4.Audit
variable {K V:Type} [DecidableEq K]

def lookup : List (K×V) → K → Option V
 | [],_=>none
 | (a,b)::xs,k=>if a=k then some b else lookup xs k

def Coherent (xs:List (K×V)) : Prop :=
 ∀ a∈xs,∀ b∈xs,a.1=b.1 → a.2=b.2

def Covers (keys:List K) (xs:List (K×V)) : Prop :=
 ∀ k∈keys,∃ v,(k,v)∈xs

def Represents (xs:List (K×V)) (meaning:K→V) : Prop :=
 ∀ x∈xs,x.2=meaning x.1

 theorem C4_T5_lookup_sound (xs:List (K×V)) (k:K) (v:V)
    (h:lookup xs k=some v) : (k,v)∈xs := by
  induction xs with
  | nil=>simp [lookup] at h
  | cons a xs ih=>
    by_cases ha:a.1=k
    · have hv:a.2=v := by simpa [lookup,ha] using h
      have eq:a=(k,v) := Prod.ext ha hv
      simp [eq]
    · have hh:lookup xs k=some v := by simpa [lookup,ha] using h
      exact List.mem_cons_of_mem a (ih hh)

 theorem C4_T5_lookup_complete (xs:List (K×V)) (h:Coherent xs)
    (k:K) (v:V) (hm:(k,v)∈xs) : lookup xs k=some v := by
  induction xs with
  | nil=>simp at hm
  | cons a xs ih=>
    by_cases ha:a.1=k
    · have hv:a.2=v := h a (by simp) (k,v) hm ha
      simp [lookup,ha,hv]
    · have mem:(k,v)∈xs := by
        rcases List.mem_cons.mp hm with e|e
        · exact False.elim (ha (congrArg Prod.fst e.symm))
        · exact e
      have coherent:Coherent xs := by
        intro b hb c hc eq
        exact h b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) eq
      simpa [lookup,ha] using ih coherent mem

 theorem C4_T5_meaning_implies_coherence (xs:List (K×V)) (m:K→V)
    (h:Represents xs m) : Coherent xs := by
  intro a ha b hb eq
  rw [h a ha,h b hb,eq]

 theorem C4_T5_merge_correct (keys:List K) (xs:List (K×V)) (m:K→V)
    (cov:Covers keys xs) (sem:Represents xs m) :
    ∀ k∈keys,lookup xs k=some (m k) := by
  intro k hk
  obtain ⟨v,hv⟩:=cov k hk
  have e:v=m k:=sem (k,v) hv
  rw [←e]
  exact C4_T5_lookup_complete xs (C4_T5_meaning_implies_coherence xs m sem) k v hv

 theorem C4_T5_covered_unique (keys:List K) (xs:List (K×V)) (m n:K→V)
    (cov:Covers keys xs) (hm:Represents xs m) (hn:Represents xs n) :
    ∀ k∈keys,m k=n k := by
  intro k hk
  obtain ⟨v,hv⟩:=cov k hk
  exact (hm (k,v) hv).symm.trans (hn (k,v) hv)

 theorem C4_T5_conflict_refutes_global (xs:List (K×V)) (a b:K×V)
    (ha:a∈xs) (hb:b∈xs) (key:a.1=b.1) (neq:a.2≠b.2) :
    ¬ ∃ m:K→V,Represents xs m := by
  rintro ⟨m,h⟩
  exact neq (C4_T5_meaning_implies_coherence xs m h a ha b hb key)

 theorem C4_T5_no_unseen_readback (xs:List (K×V)) (k:K)
    (h:∀ v,(k,v)∉xs) : lookup xs k=none := by
  cases eq:lookup xs k with
  | none=>rfl
  | some v=>exact False.elim (h v (C4_T5_lookup_sound xs k v eq))

 theorem C4_T5_cell_append_coherence (xs ys:List (K×V)) (m:K→V)
    (hx:Represents xs m) (hy:Represents ys m) : Represents (xs++ys) m := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hx a ha
  · exact hy a ha

end C4.Audit
