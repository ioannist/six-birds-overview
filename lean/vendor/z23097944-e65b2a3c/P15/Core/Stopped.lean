import P15.Core.Outcomes

open scoped BigOperators
namespace P15.Stopped
open LadderCompose P15.FiniteLaw

/-- A common exception carrier retains the protected failure payload. -/
structure Arrow (E A B : Type) [Fintype E] [Fintype B]
    [DecidableEq E] [DecidableEq B] where
  law : Law (E ⊕ A) (E ⊕ B)
  absorbs : ∀ e x, law (.inl e) x=if x=Sum.inl e then 1 else 0

variable [Fintype E] [DecidableEq E]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

@[ext] theorem ext (K L : Arrow E A B) (h : K.law=L.law) : K=L := by
  cases K; cases L; cases h; rfl

def identity : Arrow E A A where
  law := FiniteLaw.identity
  absorbs := by intro e x; simp [FiniteLaw.identity,StochasticKernel.identity,identityKernel,eq_comm]

def comp (K : Arrow E A B) (L : Arrow E B C) : Arrow E A C where
  law := FiniteLaw.comp K.law L.law
  absorbs := by
    intro e x
    change (∑ y, K.law (.inl e) y * L.law y x)=_
    simp only [K.absorbs]
    simpa using L.absorbs e x

@[simp] theorem P15_T1_left_unit (K : Arrow E A B) : comp identity K=K := by
  apply ext; exact FiniteLaw.left_unit K.law
@[simp] theorem P15_T1_right_unit (K : Arrow E A B) : comp K identity=K := by
  apply ext; exact FiniteLaw.right_unit K.law

theorem P15_T1_assoc (K : Arrow E A B) (L : Arrow E B C) (M : Arrow E C D) :
    comp (comp K L) M=comp K (comp L M) := by
  apply ext; exact FiniteLaw.assoc K.law L.law M.law

theorem P15_T1_failure_mass (K : Arrow E A B) (L : Arrow E B C) (a : A) (e : E) :
    (comp K L).law (.inr a) (.inl e)=
      K.law (.inr a) (.inl e)+∑ b,K.law (.inr a) (.inr b)*L.law (.inr b) (.inl e) := by
  change (∑ y,K.law (.inr a) y*L.law y (.inl e))=_
  rw [Fintype.sum_sum_type]
  simp [L.absorbs]

/-- The ordinary partial map is an independently typed special case. -/
def mapPartial (f : A → Option B) : Unit ⊕ A → Unit ⊕ B
 | .inl u => .inl u
 | .inr a => match f a with | none => .inl () | some b => .inr b

def ofPartial (f : A → Option B) : Arrow Unit A B where
  law := point (mapPartial f)
  absorbs := by intro e x; simp [point,mapPartial,eq_comm]

theorem P15_T1_partial_map_comp (f : A → Option B) (g : B → Option C) :
    mapPartial (Partial.comp f g)=mapPartial g ∘ mapPartial f := by
  funext x
  cases x with
  | inl u => rfl
  | inr a => cases h:f a <;> simp [mapPartial,Partial.comp,h]

theorem P15_T1_partial_kernel_comp (f : A → Option B) (g : B → Option C) :
    comp (ofPartial f) (ofPartial g)=ofPartial (Partial.comp f g) := by
  apply ext
  change FiniteLaw.comp (point (mapPartial f)) (point (mapPartial g))=point _
  rw [point_comp,← P15_T1_partial_map_comp]

theorem P15_T1_partial_kernel_identity :
    ofPartial (Partial.identity : A → Option A)=identity := by
  apply ext
  have h : mapPartial (Partial.identity : A → Option A)=id := by
    funext x; cases x <;> rfl
  change point (mapPartial (Partial.identity : A → Option A))=FiniteLaw.identity
  rw [h,point_id]

theorem P15_T1_partial_faithful (f g : A → Option B)
    (h : ofPartial f=ofPartial g) : f=g := by
  have hp : point (mapPartial f)=point (mapPartial g) := congrArg Arrow.law h
  have he := point_injective hp
  funext a
  have hc := congrFun he (.inr a)
  cases hf:f a <;> cases hg:g a <;> simp_all [mapPartial]

end P15.Stopped
