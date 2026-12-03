import C3.Gluing.Classification
import LadderCompose.Stochastic
open scoped BigOperators
namespace C3.Dynamics
open LadderCompose
variable {S W A : Type} [Fintype S] [Fintype W] [DecidableEq W]

def projection (q:S→W) : StochasticKernel S W where
  val := fun s w => if q s=w then 1 else 0
  nonnegative := by intros; split <;> norm_num
  row_mass_one := by intro s; simp [rowMass]

def push (q:S→W) (mu:S→Rat) : W→Rat := rowMul mu (projection q).val

theorem C3_T3_push_formula (q:S→W) (mu:S→Rat) (w:W) :
    push q mu w = ∑s, if q s=w then mu s else 0 := by
  simp [push,rowMul,projection,mul_ite]

theorem C3_T3_push_mass (q:S→W) (mu:S→Rat) :
    rowMass (push q mu)=rowMass mu :=
  StochasticKernel.rowMass_rowMul mu (projection q)

theorem C3_T3_push_nonnegative (q:S→W) (mu:S→Rat) (h:∀ s, 0 ≤ mu s) :
    ∀ w, 0 ≤ push q mu w := by
  intro w; exact Finset.sum_nonneg (fun s _=>mul_nonneg (h s) ((projection q).nonnegative s w))

structure Controlled (S A : Type) [Fintype S] where
  enabled:S→A→Bool
  row:S→A→S→Rat
  nonnegative:∀s a t,0≤row s a t
  normalized:∀s a,enabled s a=true → rowMass (row s a)=1

structure Presentation (S W:Type) where
  q:S→W
  representative:W→S
  right_inverse:∀w,q (representative w)=w

def Stable (M:Controlled S A) (q:S→W) : Prop :=
  (∀s t,q s=q t → ∀a,M.enabled s a=M.enabled t a) ∧
  (∀s t,q s=q t → ∀a,M.enabled s a=true → push q (M.row s a)=push q (M.row t a))

def enclose (M:Controlled S A) (p:Presentation S W) : Controlled W A where
  enabled:=fun w a=>M.enabled (p.representative w) a
  row:=fun w a=>push p.q (M.row (p.representative w) a)
  nonnegative:=by intro w a; exact C3_T3_push_nonnegative _ _ (M.nonnegative _ _)
  normalized:=by intro w a ha; rw [C3_T3_push_mass]; exact M.normalized _ _ ha

theorem C3_T3_admission (M:Controlled S A) (p:Presentation S W) (h:Stable M p.q) (s:S) (a:A) :
    (enclose M p).enabled (p.q s) a=M.enabled s a := by
  exact h.1 _ _ (p.right_inverse _) a

theorem C3_T3_row_descent (M:Controlled S A) (p:Presentation S W) (h:Stable M p.q)
    (s:S) (a:A) (ha:M.enabled s a=true) :
    (enclose M p).row (p.q s) a=push p.q (M.row s a) := by
  exact (h.2 s (p.representative (p.q s)) (p.right_inverse _).symm a ha).symm

theorem C3_T3_representative_independent (M:Controlled S A) (p r:Presentation S W)
    (hq:p.q=r.q) (h:Stable M p.q) (w:W) (a:A)
    (ha:M.enabled (p.representative w) a=true) :
    (enclose M p).enabled w a=(enclose M r).enabled w a ∧
    (enclose M p).row w a=(enclose M r).row w a := by
  have he:p.q (p.representative w)=p.q (r.representative w) := by
    rw [p.right_inverse,hq,r.right_inverse]
  constructor
  · exact h.1 _ _ he a
  · simpa [enclose,hq] using h.2 _ _ he a ha

theorem C3_T3_admission_obstruction (M:Controlled S A) (q:S→W) (s t:S) (a:A)
    (same:q s=q t) (different:M.enabled s a≠M.enabled t a) : ¬Stable M q := by
  intro h; exact different (h.1 s t same a)

theorem C3_T3_law_obstruction (M:Controlled S A) (q:S→W) (s t:S) (a:A)
    (same:q s=q t) (ha:M.enabled s a=true)
    (different:push q (M.row s a)≠push q (M.row t a)) : ¬Stable M q := by
  intro h; exact different (h.2 s t same a ha)

/-- The literal compiler's inverse presentation is stable without assuming
lumpability: equal rich keys already recover the same original state. -/
theorem C3_T3_injective_stable (M:Controlled S A) (q:S→W) (h:Function.Injective q) : Stable M q := by
  constructor
  · intro s t he a; exact congrArg (fun x=>M.enabled x a) (h he)
  · intro s t he a ha; exact congrArg (fun x=>push q (M.row x a)) (h he)

/-- General finite-word lifting uses actual commuting kernels. -/
theorem C3_T3_push_step (q:S→W) (mu:S→Rat)
    (K:Kernel S S) (L:Kernel W W)
    (h:∀s,push q (K s)=L (q s)) :
    push q (rowMul mu K)=rowMul (push q mu) L := by
  have square:kernelComp K (projection q).val=kernelComp (projection q).val L := by
    funext s w
    have hs:=congrFun (h s) w
    simpa [kernelComp,projection,push,rowMul,ite_mul] using hs
  calc
    push q (rowMul mu K)=rowMul mu (kernelComp K (projection q).val) :=
      rowMul_kernelComp mu K (projection q).val
    _=rowMul mu (kernelComp (projection q).val L) := by rw [square]
    _=rowMul (push q mu) L := (rowMul_kernelComp mu (projection q).val L).symm

def evolve {T:Type} [Fintype T] : List (Kernel T T) → (T→Rat) → (T→Rat)
 | [],mu=>mu
 | K::ks,mu=>evolve ks (rowMul mu K)

theorem C3_T3_finite_word (q:S→W) (ks:List (Kernel S S × Kernel W W))
    (h:∀p∈ks,∀s,push q (p.1 s)=p.2 (q s)) (mu:S→Rat) :
    push q (evolve (ks.map Prod.fst) mu)=evolve (ks.map Prod.snd) (push q mu) := by
  induction ks generalizing mu with
  | nil=>rfl
  | cons p ps ih=>
    simp only [List.map_cons,evolve]
    rw [ih (by intro z hz; exact h z (by simp [hz]))]
    rw [C3_T3_push_step q mu p.1 p.2 (h p (by simp))]

/-- A whole-visible, everywhere admitted selection gives a genuine step kernel.
More limited experiments use this only on their positive reached support. -/
def selected (M:Controlled S A) (sigma:S→A) (ad:∀s,M.enabled s (sigma s)=true) :
    StochasticKernel S S where
  val:=fun s=>M.row s (sigma s)
  nonnegative:=fun s=>M.nonnegative s (sigma s)
  row_mass_one:=fun s=>M.normalized s (sigma s) (ad s)

theorem C3_T3_selected_square (M:Controlled S A) (p:Presentation S W) (h:Stable M p.q)
    (sigma:W→A) (ad:∀s,M.enabled s (sigma (p.q s))=true) :
    ∀s,push p.q (M.row s (sigma (p.q s)))=(enclose M p).row (p.q s) (sigma (p.q s)) := by
  intro s; exact (C3_T3_row_descent M p h s _ (ad s)).symm


theorem C3_T3_descent_iff (M:Controlled S A) (p:Presentation S W) :
    Stable M p.q ↔ ∃N:Controlled W A,
      (∀s a,N.enabled (p.q s) a=M.enabled s a) ∧
      (∀s a,M.enabled s a=true → N.row (p.q s) a=push p.q (M.row s a)) := by
  constructor
  · intro h; exact ⟨enclose M p,C3_T3_admission M p h,C3_T3_row_descent M p h⟩
  · rintro ⟨N,hm,hr⟩
    have menus:∀s t,p.q s=p.q t → ∀a,M.enabled s a=M.enabled t a := by
      intro s t he a
      rw [←hm s a,←hm t a,he]
    refine ⟨menus,?_⟩
    intro s t he a ha
    have ht:M.enabled t a=true := (menus s t he a).symm.trans ha
    rw [←hr s a ha,←hr t a ht,he]

end C3.Dynamics
