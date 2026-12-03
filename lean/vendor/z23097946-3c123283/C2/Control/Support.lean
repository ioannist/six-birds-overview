import C2.Control.Kernel

/-! Exact support of the actual C2 interpreter law. Zero-weight atoms carry no
adverse transition; every strictly positive weight is retained, however small. -/
namespace C2.Control
open C1 C1.FiniteLaw
open scoped BigOperators

 def support (mu : Law S) : List S :=
   (mu.atoms.filter (fun a=>decide (0<a.2))).map Prod.fst

 theorem mem_support (mu : Law S) (s : S) :
    s∈support mu ↔ ∃ w,(s,w)∈mu.atoms ∧ 0<w := by
  simp only [support,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,w⟩,⟨hm,hp⟩,he⟩
    change a = s at he
    subst a
    exact ⟨w,hm,hp⟩
  · rintro ⟨w,hm,hp⟩; exact ⟨(s,w),⟨hm,hp⟩,rfl⟩

 theorem positive_atom (xs : Atoms S) (hn:∀ a w,(a,w)∈xs → 0≤w)
    (hp:0<expectAtoms xs (fun _=>1)) : ∃ a w,(a,w)∈xs ∧ 0<w := by
  induction xs with
  | nil=>simp at hp
  | cons pair xs ih=>
    rcases pair with ⟨a,w⟩
    by_cases hw:0<w
    · exact ⟨a,w,by simp,hw⟩
    · have hnon:=hn a w (by simp)
      have he:w=0 := by linarith
      have ht:0<expectAtoms xs (fun _=>1) := by simpa [he] using hp
      obtain ⟨b,v,hm,hv⟩:=ih (fun b v h=>hn b v (List.mem_cons_of_mem _ h)) ht
      exact ⟨b,v,List.mem_cons_of_mem _ hm,hv⟩

 theorem C2_T3_normalized_support_nonempty (mu : Law S) : support mu≠[] := by
  have hp:0<expectAtoms mu.atoms (fun _=>1) := by rw [mu.normalized]; norm_num
  obtain ⟨s,w,hm,hw⟩:=positive_atom mu.atoms mu.nonnegative hp
  intro he
  have h:=(mem_support mu s).mpr ⟨w,hm,hw⟩
  simp [he] at h

 theorem C2_T3_every_iff_support (mu : Law S) (P : S → Prop) :
    Every mu P ↔ ∀ s,s∈support mu → P s := by
  constructor
  · intro h s hs
    obtain ⟨w,hw,hp⟩:=(mem_support mu s).mp hs
    exact h s w hw hp
  · intro h s w hm hp
    exact h s ((mem_support mu s).mpr ⟨w,hm,hp⟩)

 theorem map_atoms (mu : Law S) (f : S → T) :
    (C1.FiniteLaw.map mu f).atoms=mu.atoms.map (fun p=>(f p.1,p.2)) := by
  change bindAtoms mu.atoms (fun a=>(pure (f a)).atoms)=_
  induction mu.atoms with
  | nil=>rfl
  | cons p ps ih=>
      rcases p with ⟨a,w⟩
      rw [bindAtoms_cons,ih]
      simp [weighted,C1.FiniteLaw.pure]

 theorem C2_T3_actual_support [DecidableEq T] (mu : Law S) (f : S → T) (t : T) :
    t∈support (C1.FiniteLaw.map mu f) ↔ ∃ a w,(a,w)∈mu.atoms ∧ 0<w ∧ f a=t := by
  rw [mem_support,map_atoms]
  constructor
  · rintro ⟨w,hm,hp⟩
    obtain ⟨⟨a,v⟩,hin,he⟩:=List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    exact ⟨a,v,hin,he.2 ▸ hp,he.1⟩
  · rintro ⟨a,w,hm,hp,he⟩
    exact ⟨w,List.mem_map.mpr ⟨(a,w),hm,by simp [he]⟩,hp⟩

noncomputable def liveCarrier : TypedWhy.FiniteCarrier C2.Live where
  size:=Fintype.card C2.Live
  encode:=Fintype.equivFin C2.Live
  decode:=(Fintype.equivFin C2.Live).symm
  decode_encode:=(Fintype.equivFin C2.Live).symm_apply_apply
  encode_decode:=(Fintype.equivFin C2.Live).apply_symm_apply

noncomputable def actualSystem (c : C2.Config)
    (rho : C2.Move → C2.Live → Law (Execution.Key → Option Nat)) : System C2.Live C2.Move where
  states:=liveCarrier
  safe:=fun s=>decide (C2.Safety.Safe c s)
  moves:=fun s=>[C2.Move.serve,C2.Move.wait].filter (fun m=>C2.allowed (C2.schedulerView s) m)
  post:=fun s m=>support (C2.microLaw c s m (rho m s))

 theorem C2_T3_post_is_actual (c : C2.Config)
    (rho : C2.Move → C2.Live → Law (Execution.Key → Option Nat))
    (s t : C2.Live) (m : C2.Move) :
    t∈(actualSystem c rho).post s m ↔
      ∃ a w,(a,w)∈(rho m s).atoms ∧ 0<w ∧ C2.selected c s m a=t :=
   C2_T3_actual_support (rho m s) (fun a=>C2.selected c s m a) t

 theorem C2_T3_retained_response_safe (c : C2.Config)
    (rho : C2.Move → C2.Live → Law (Execution.Key → Option Nat))
    (s : C2.State) (m : C2.Move) (a : Execution.Key → Option Nat)
    (hs:kernel (actualSystem c rho) s.live=true)
    (hm:m∈(actualSystem c rho).moves s.live)
    (ha:∃ w,(a,w)∈(rho m s.live).atoms ∧ 0<w) :
    kernel (actualSystem c rho) (C2.advance c s ⟨m,a⟩).1.live=true := by
  obtain ⟨w,hmem,hw⟩:=ha
  have hp:C2.selected c s.live m a∈(actualSystem c rho).post s.live m :=
    (C2_T3_post_is_actual c rho s.live _ m).mpr ⟨a,w,hmem,hw,rfl⟩
  rw [C2.C2_T1_project_step]
  exact (((C2_T3_kernel_fixed _ s.live).mp hs).2.2 m hm).2 _ hp

end C2.Control
