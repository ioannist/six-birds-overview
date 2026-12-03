import EffectiveReceipts.Receipt.History

namespace EffectiveReceipts.Support
open Receipt

/-- Versioned source keys; all roles and repeats remain in originHistory. -/
def actual {G B W} {P : @SourcingPolicy G B W} {r} (d : ReceiptDerivation P r) : Finset Nat :=
  ((originHistory d).map (fun o=>o.source.key)).toFinset

/-- Base-admitted origins are retained historically, but are not a NEW imported
source relative to this package. This is not an instrument-free free label. -/
def relative {G B W} {P : @SourcingPolicy G B W} {r} (d : ReceiptDerivation P r) : Finset Nat :=
  actual d \ P.scope.nativeSources.image SourceRef.key

theorem actual_contains {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) {o : Origin} (h:o∈originHistory d) : o.source.key∈actual d := by
  simp only [actual,List.mem_toFinset,List.mem_map]
  exact ⟨o,h,rfl⟩

theorem relative_subset_actual {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) : relative d⊆actual d := Finset.sdiff_subset

/-- Exact membership decomposition. List order/repeats affect history, whereas
source membership depends only on existence of a covered child occurrence. -/
theorem relative_rule_mem {G B W} {P : @SourcingPolicy G B W}
    (F r w order cover child e binding) (s : Nat) :
    s∈relative (@ReceiptDerivation.rule G B W P F r w order cover child e binding) ↔
      ((∃o∈e.origins,o.source.key=s) ∧ s∉P.scope.nativeSources.image SourceRef.key) ∨
      ∃p : {x //x∈F},s∈relative (child p) := by
  constructor
  · intro hs
    rcases Finset.mem_sdiff.mp hs with ⟨hin,hout⟩
    obtain ⟨o,ho,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hin)
    obtain ⟨orig,horig,hoo⟩ := List.mem_flatten.mp ho
    obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp horig
    rcases List.mem_append.mp hev with hc|hevent
    · obtain ⟨hist,histmem,evmem⟩ := List.mem_flatten.mp hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp histmem
      exact Or.inr ⟨p,Finset.mem_sdiff.mpr ⟨by
        rw [←he]
        exact actual_contains _ (origins_preserved _ evmem hoo),hout⟩⟩
    · have heq : ev=e := List.mem_singleton.mp hevent
      subst ev
      exact Or.inl ⟨⟨o,hoo,he⟩,hout⟩
  · rintro (⟨⟨o,ho,he⟩,hn⟩ | ⟨p,hp⟩)
    · refine Finset.mem_sdiff.mpr ⟨?_,hn⟩
      rw [←he]
      exact actual_contains _ (origins_preserved _
        (node_history_retained F r w order cover child e binding) ho)
    · rcases Finset.mem_sdiff.mp hp with ⟨hin,hout⟩
      obtain ⟨o,ho,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hin)
      obtain ⟨orig,horig,hoo⟩ := List.mem_flatten.mp ho
      obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp horig
      refine Finset.mem_sdiff.mpr ⟨?_,hout⟩
      rw [←he]
      exact actual_contains _ (origins_preserved _
        (child_history_retained F r w order cover child e binding p hev) hoo)

/-- Feasibility uses availability of a finite source budget, not equality with
one arbitrarily selected derivation's support. -/
def Feasible {G B W} (P : @SourcingPolicy G B W) (r : Nat) (S : Finset Nat) : Prop :=
  ∃d : ReceiptDerivation P r, relative d⊆S

theorem feasible_mono {G B W} {P : @SourcingPolicy G B W} {r S T}
    (hST:S⊆T) (h:Feasible P r S) : Feasible P r T := by
  rcases h with ⟨d,hd⟩; exact ⟨d,Finset.Subset.trans hd hST⟩
end EffectiveReceipts.Support
