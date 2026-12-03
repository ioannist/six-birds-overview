import C2.Control.Support

/-! A completely checked forward-closed finite region computes exactly the
restriction of the global greatest kernel. Reachability is NOT itself viability.
The bridge fields are local table equations, never an assumed global safe set. -/
namespace C2.Control

structure Embedding (A : System S M) (B : System T M) where
  incl : T → S
  injective : Function.Injective incl
  safe : ∀ t,B.safe t=A.safe (incl t)
  moves : ∀ t,B.moves t=A.moves (incl t)
  post : ∀ t m,m∈B.moves t → (B.post t m).map incl=A.post (incl t) m

theorem C2_T3_region_pullback (A : System S M) (B : System T M) (e : Embedding A B)
    (X : S → Prop) (t : T) (h:Pre A X (e.incl t)) : Pre B (fun u=>X (e.incl u)) t := by
  obtain ⟨hs,hm,hp⟩:=h
  refine ⟨(e.safe t).trans hs,?_,?_⟩
  · intro hn; apply hm; rw [←e.moves t,hn]
  · intro m hmem
    have am:m∈A.moves (e.incl t) := by rw [←e.moves t]; exact hmem
    obtain ⟨hn,hall⟩:=hp m am
    constructor
    · intro hb; apply hn; rw [←e.post t m hmem,hb]; rfl
    · intro u hu
      apply hall (e.incl u)
      rw [←e.post t m hmem]
      exact List.mem_map.mpr ⟨u,hu,rfl⟩

theorem C2_T3_region_image (A : System S M) (B : System T M) (e : Embedding A B)
    (X : T → Prop) (h:Postfixed B X) : Postfixed A (fun s=>∃ t,X t ∧ e.incl t=s) := by
  rintro s ⟨t,ht,rfl⟩
  obtain ⟨hs,hm,hp⟩:=h t ht
  refine ⟨(e.safe t).symm.trans hs,?_,?_⟩
  · intro he; apply hm; rw [e.moves t,he]
  · intro m hmem
    have bm:m∈B.moves t := by rw [e.moves t]; exact hmem
    obtain ⟨hn,hall⟩:=hp m bm
    constructor
    · intro he
      have hmap:(B.post t m).map e.incl=[] := (e.post t m bm).trans he
      exact hn (List.map_eq_nil_iff.mp hmap)
    · intro u hu
      rw [←e.post t m bm] at hu
      obtain ⟨v,hv,he⟩:=List.mem_map.mp hu
      exact ⟨v,hall v hv,he⟩

theorem C2_T3_closed_region_exact [DecidableEq S] [DecidableEq T] [DecidableEq M]
    (A : System S M) (B : System T M) (e : Embedding A B) (t : T) :
    kernel B t=true ↔ kernel A (e.incl t)=true := by
  constructor
  · intro ht
    have himg:=C2_T3_region_image A B e (fun u=>kernel B u=true)
      (fun u hu=>(C2_T3_kernel_fixed B u).mp hu)
    exact C2_T3_kernel_greatest A _ himg (e.incl t) ⟨t,ht,rfl⟩
  · intro ht
    apply C2_T3_kernel_greatest B (fun u=>kernel A (e.incl u)=true) _ t ht
    intro u hu
    exact C2_T3_region_pullback A B e _ u ((C2_T3_kernel_fixed A (e.incl u)).mp hu)

/-- Restriction of a finite law. Outside atoms may be discarded ONLY when their
weight is zero, as follows from the positive-support invariant. -/
def restrictedAtoms (xs : C1.FiniteLaw.Atoms S) (K : S → Bool) :
    C1.FiniteLaw.Atoms {s // K s=true} :=
  xs.filterMap (fun aw=>if h:K aw.1=true then some (⟨aw.1,h⟩,aw.2) else none)

theorem restricted_expect (xs : C1.FiniteLaw.Atoms S) (K : S → Bool)
    (hn:∀ s w,(s,w)∈xs → 0≤w)
    (closed:∀ s w,(s,w)∈xs → 0<w → K s=true) (f : S → Rat) :
    C1.FiniteLaw.expectAtoms (restrictedAtoms xs K) (fun s=>f s.val)=C1.FiniteLaw.expectAtoms xs f := by
  induction xs with
  | nil=>rfl
  | cons aw xs ih=>
    rcases aw with ⟨a,w⟩
    have hi:=ih (fun s v h=>hn s v (List.mem_cons_of_mem _ h))
      (fun s v h hv=>closed s v (List.mem_cons_of_mem _ h) hv)
    by_cases hk:K a=true
    · have hcons : restrictedAtoms ((a,w)::xs) K =
          (⟨a,hk⟩,w)::restrictedAtoms xs K := by simp [restrictedAtoms,hk]
      rw [hcons,C1.FiniteLaw.expect_cons,C1.FiniteLaw.expect_cons,hi]
    · have hw:0≤w:=hn a w (by simp)
      have hz:w=0 := by
        by_contra he
        have hp:0<w := lt_of_le_of_ne hw (Ne.symm he)
        exact hk (closed a w (by simp) hp)
      have hcons : restrictedAtoms ((a,w)::xs) K = restrictedAtoms xs K := by
        simp [restrictedAtoms,hk]
      rw [hcons,hi,C1.FiniteLaw.expect_cons,hz]
      norm_num

 def restrictLaw (mu : C1.FiniteLaw.Law S) (K : S → Bool)
    (h:C1.FiniteLaw.Every mu (fun s=>K s=true)) : C1.FiniteLaw.Law {s // K s=true} where
  atoms:=restrictedAtoms mu.atoms K
  nonnegative:=by
    intro a w ha
    obtain ⟨⟨s,v⟩,hm,he⟩:=List.mem_filterMap.mp ha
    split at he
    · cases he; exact mu.nonnegative s v hm
    · cases he
  normalized:=by
    have he:=restricted_expect mu.atoms K mu.nonnegative h (fun _=>1)
    exact he.trans mu.normalized

 theorem C2_T3_restriction_no_conditioning (mu : C1.FiniteLaw.Law S) (K : S → Bool)
    (h:C1.FiniteLaw.Every mu (fun s=>K s=true)) (f : S → Rat) :
    C1.FiniteLaw.expect (restrictLaw mu K h) (fun s=>f s.val)=C1.FiniteLaw.expect mu f :=
  restricted_expect mu.atoms K mu.nonnegative h f

 theorem C2_T3_positive_exit_forbids_restriction (mu : C1.FiniteLaw.Law S)
    (K : S → Bool) (s : S) (hs:s∈support mu) (out:K s=false) :
    ¬ C1.FiniteLaw.Every mu (fun t=>K t=true) := by
  intro h
  have hh:=(C2_T3_every_iff_support mu _).mp h s hs
  rw [out] at hh; cases hh

end C2.Control
