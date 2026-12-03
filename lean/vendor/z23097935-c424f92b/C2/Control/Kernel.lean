import C2.Phase2
import TypedWhy.Control.Policy
import Mathlib.Tactic

/-! C2-T3: fixed local policy, ALL admitted scheduling moves.  The one B1
control below is a unit adapter, not a controller reading the global state.
B1 owns the actual synchronous finite descent and its termination argument. -/
namespace C2.Control
universe u v

structure System (S : Type u) (M : Type v) where
  states : TypedWhy.FiniteCarrier S
  safe : S → Bool
  moves : S → List M
  post : S → M → List S

def Pre (G : System S M) (X : S → Prop) (s : S) : Prop :=
  G.safe s=true ∧ G.moves s≠[] ∧
    ∀ m, m∈G.moves s → G.post s m≠[] ∧ ∀ t, t∈G.post s m → X t

def Postfixed (G : System S M) (X : S → Prop) : Prop := ∀ s,X s → Pre G X s

def joined (G : System S M) (s : S) : List S := (G.moves s).flatMap (G.post s)

def eligible [DecidableEq S] [DecidableEq M] (G : System S M) (s : S) : Bool :=
  decide (G.moves s≠[]) && (G.moves s).all (fun m=>decide (G.post s m≠[]))

theorem eligible_iff [DecidableEq S] [DecidableEq M] (G : System S M) (s : S) :
    eligible G s=true ↔ G.moves s≠[] ∧ ∀ m,m∈G.moves s → G.post s m≠[] := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem mem_joined (G : System S M) (s t : S) :
    t∈joined G s ↔ ∃ m,m∈G.moves s ∧ t∈G.post s m := by
  simp [joined,List.mem_flatMap]

theorem joined_nonempty (G : System S M) (s : S) (hm:G.moves s≠[])
    (hp:∀ m,m∈G.moves s → G.post s m≠[]) : joined G s≠[] := by
  cases he:G.moves s with
  | nil=>exact False.elim (hm he)
  | cons m ms=>
    have hmem:m∈G.moves s := by simp [he]
    cases ht:G.post s m with
    | nil=>exact False.elim (hp m hmem ht)
    | cons t ts=>
      intro hz
      have h:t∈joined G s := (mem_joined G s t).mpr ⟨m,hmem,by simp [ht]⟩
      simp [hz] at h

def b1Model [DecidableEq S] [DecidableEq M] (G : System S M) : TypedWhy.ControlModel S (Fin 1) where
  states:=G.states
  actions:=TypedWhy.finCarrier 1
  safe:=G.safe
  enabled:=fun s _=>eligible G s
  successors:=fun s _=>joined G s
  acquisition:=fun _ _=>false

theorem C2_T3_B1_adapter [DecidableEq S] [DecidableEq M] (G : System S M)
    (X : S → Prop) (s : S) :
    (b1Model G).Pre (fun _ _=>true) X s ↔ Pre G X s := by
  constructor
  · rintro ⟨hs,a,he,_,_,hx⟩
    obtain ⟨hm,hp⟩:=(eligible_iff G s).mp he
    exact ⟨hs,hm,fun m h=>⟨hp m h,fun t ht=>hx t ((mem_joined G s t).mpr ⟨m,h,ht⟩)⟩⟩
  · rintro ⟨hs,hm,hp⟩
    refine ⟨hs,0,(eligible_iff G s).mpr ⟨hm,fun m h=>(hp m h).1⟩,rfl,?_,?_⟩
    · exact joined_nonempty G s hm (fun m h=>(hp m h).1)
    · intro t ht
      obtain ⟨m,h,hpost⟩:=(mem_joined G s t).mp ht
      exact (hp m h).2 t hpost

theorem pre_mono (G : System S M) {X Y : S → Prop} (h:∀ s,X s → Y s) :
    ∀ s,Pre G X s → Pre G Y s := by
  rintro s ⟨hs,hm,hp⟩
  exact ⟨hs,hm,fun m hh=>⟨(hp m hh).1,fun t ht=>h t ((hp m hh).2 t ht)⟩⟩

/-- Calls the inherited constructor. No fixedness/greatestness is input. -/
def computed [DecidableEq S] [DecidableEq M] (G : System S M) :=
  TypedWhy.computeKernel (b1Model G) (fun _ _=>true)

def kernel [DecidableEq S] [DecidableEq M] (G : System S M) : S → Bool := (computed G).contains

theorem C2_T3_kernel_fixed [DecidableEq S] [DecidableEq M] (G : System S M) (s : S) :
    kernel G s=true ↔ Pre G (fun t=>kernel G t=true) s :=
  ((computed G).fixed s).trans (C2_T3_B1_adapter G _ s)

theorem C2_T3_kernel_greatest [DecidableEq S] [DecidableEq M] (G : System S M)
    (X : S → Prop) (h:Postfixed G X) : ∀ s,X s → kernel G s=true := by
  apply (computed G).greatest X
  intro s hs
  exact (C2_T3_B1_adapter G X s).mpr (h s hs)

theorem C2_T3_kernel_safe [DecidableEq S] [DecidableEq M] (G : System S M)
    (s : S) (h:kernel G s=true) : G.safe s=true := ((C2_T3_kernel_fixed G s).mp h).1

theorem C2_T3_no_vacuous_deadlock [DecidableEq S] [DecidableEq M] (G : System S M)
    (s : S) (h:G.moves s=[] ∨ ∃ m,m∈G.moves s ∧ G.post s m=[]) : kernel G s=false := by
  cases hk:kernel G s with
  | false=>rfl
  | true=>
    obtain ⟨_,hm,hp⟩:=(C2_T3_kernel_fixed G s).mp hk
    rcases h with he | ⟨m,hin,he⟩
    · exact False.elim (hm he)
    · exact False.elim ((hp m hin).1 he)

inductive Path (G : System S M) : S → List M → S → Prop where
  | nil (s) : Path G s [] s
  | cons (s t u) (m) (ms) (hm:m∈G.moves s) (ht:t∈G.post s m)
      (tail:Path G t ms u) : Path G s (m::ms) u

theorem C2_T3_all_schedule_paths_safe [DecidableEq S] [DecidableEq M] (G : System S M)
    {s t : S} {ms : List M} (h:Path G s ms t) (hs:kernel G s=true) :
    kernel G t=true ∧ G.safe t=true := by
  induction h with
  | nil=>exact ⟨hs,C2_T3_kernel_safe G _ hs⟩
  | cons s t u m ms hm ht tail ih=>
      exact ih ((((C2_T3_kernel_fixed G s).mp hs).2.2 m hm).2 t ht)

theorem C2_T3_extendible [DecidableEq S] [DecidableEq M] (G : System S M)
    (s : S) (hs:kernel G s=true) : ∃ m t,m∈G.moves s ∧ t∈G.post s m ∧ kernel G t=true := by
  obtain ⟨_,hm,hp⟩:=(C2_T3_kernel_fixed G s).mp hs
  cases he:G.moves s with
  | nil=>exact False.elim (hm he)
  | cons m ms=>
    have hin:m∈G.moves s := by simp [he]
    cases ht:G.post s m with
    | nil=>exact False.elim ((hp m hin).1 ht)
    | cons t ts=>
        refine ⟨m,t,?_,?_,?_⟩
        · exact List.mem_cons_self
        · exact ht.symm ▸ List.mem_cons_self
        · exact (hp m hin).2 t (ht.symm ▸ List.mem_cons_self)

end C2.Control
