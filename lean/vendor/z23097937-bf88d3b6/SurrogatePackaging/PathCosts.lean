import SurrogatePackaging.Morphisms
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Card

/-! Finite path minimization, not an assumed optimizer. A walk consists of a
start vertex and a list of successive vertices; [] is the empty-edge walk.
Loop erasure and the finite subtype of simple routes establish attainment. -/
namespace SurrogatePackaging.PathCompletion
noncomputable section
attribute [local instance] Classical.propDecidable

inductive Mode where
  | additive
  | bottleneck
  deriving DecidableEq, Repr

def combine : Mode → ℚ → ℚ → ℚ
  | .additive, a, b => a + b
  | .bottleneck, a, b => max a b

theorem combine_mono (m : Mode) {a b c e : ℚ} (h : a ≤ c) (k : b ≤ e) :
    combine m a b ≤ combine m c e := by
  cases m
  · exact add_le_add h k
  · exact max_le_max h k

theorem combine_assoc (m : Mode) (a b c : ℚ) :
    combine m (combine m a b) c = combine m a (combine m b c) := by
  cases m
  · exact add_assoc a b c
  · exact max_assoc a b c

theorem combine_comm (m : Mode) (a b : ℚ) : combine m a b = combine m b a := by
  cases m
  · exact add_comm a b
  · exact max_comm a b

theorem combine_zero (m : Mode) {a : ℚ} (h : 0 ≤ a) : combine m a 0 = a := by
  cases m <;> simp [combine, max_eq_left h]

theorem zero_combine (m : Mode) {a : ℚ} (h : 0 ≤ a) : combine m 0 a = a := by
  rw [combine_comm]; exact combine_zero m h

theorem combine_nonneg (m : Mode) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ combine m a b := by
  cases m
  · exact add_nonneg ha hb
  · exact le_trans ha (le_max_left _ _)

theorem right_le_combine (m : Mode) {a b : ℚ} (ha : 0 ≤ a) : b ≤ combine m a b := by
  cases m
  · exact le_add_of_nonneg_left ha
  · exact le_max_right _ _

variable {X Y : Type}

def finish : X → List X → X
  | x, [] => x
  | _, y :: l => finish y l

def cost (m : Mode) (d : Dissimilarity X) : X → List X → ℚ
  | _, [] => 0
  | x, y :: l => combine m (d.dist x y) (cost m d y l)

@[simp] theorem finish_nil (x : X) : finish x [] = x := rfl
@[simp] theorem finish_cons (x y : X) (l : List X) : finish x (y :: l) = finish y l := rfl
@[simp] theorem cost_nil (m : Mode) (d : Dissimilarity X) (x : X) : cost m d x [] = 0 := rfl
@[simp] theorem cost_cons (m : Mode) (d : Dissimilarity X) (x y : X) (l : List X) :
    cost m d x (y :: l) = combine m (d.dist x y) (cost m d y l) := rfl

theorem cost_nonnegative (m : Mode) (d : Dissimilarity X) (x : X) (l : List X) :
    0 ≤ cost m d x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y l ih => exact combine_nonneg m (d.nonnegative x y) (ih y)

theorem finish_append (x : X) (l r : List X) :
    finish x (l ++ r) = finish (finish x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

theorem cost_append (m : Mode) (d : Dissimilarity X) (x : X) (l r : List X) :
    cost m d x (l ++ r) = combine m (cost m d x l) (cost m d (finish x l) r) := by
  induction l generalizing x with
  | nil => exact (zero_combine m (cost_nonnegative m d x r)).symm
  | cons y l ih =>
    change combine m (d.dist x y) (cost m d y (l ++ r)) = _
    rw [ih]
    exact (combine_assoc m _ _ _).symm

/-- Suffix extraction never increases either nonnegative path objective. -/
theorem suffix_from_member (m : Mode) (d : Dissimilarity X) (l : List X) :
    ∀ a x, x ∈ a :: l → (a :: l).Nodup →
    ∃ t, (x :: t).Nodup ∧ finish x t = finish a l ∧
      cost m d x t ≤ cost m d a l ∧ t.length ≤ l.length := by
  induction l with
  | nil =>
    intro a x hx hn
    have hx' : x = a := by simpa using hx
    subst x
    exact ⟨[], by simp, rfl, le_rfl, le_rfl⟩
  | cons b l ih =>
    intro a x hx hn
    by_cases hxa : x = a
    · subst x; exact ⟨b :: l, hn, rfl, le_rfl, le_rfl⟩
    · have hx' : x ∈ b :: l := (List.mem_cons.mp hx).resolve_left hxa
      obtain ⟨t,ht,he,hc,hl⟩ := ih b x hx' (List.nodup_cons.mp hn).2
      refine ⟨t,ht,he,?_,le_trans hl (by simp)⟩
      exact le_trans hc (right_le_combine m (d.nonnegative a b))

/-- Every walk has a simple same-endpoint walk of no greater cost or length.
This is an induction constructing the witnesses, not a simple-path hypothesis. -/
theorem erase_loops_exists (m : Mode) (d : Dissimilarity X) (l : List X) :
    ∀ x, ∃ r, (x :: r).Nodup ∧ finish x r = finish x l ∧
      cost m d x r ≤ cost m d x l ∧ r.length ≤ l.length := by
  induction l with
  | nil => intro x; exact ⟨[],by simp,rfl,le_rfl,le_rfl⟩
  | cons y l ih =>
    intro x
    obtain ⟨r,hn,he,hc,hl⟩ := ih y
    by_cases hx : x ∈ y :: r
    · obtain ⟨t,ht,het,hct,hlt⟩ := suffix_from_member m d r y x hx hn
      refine ⟨t,ht,het.trans he,?_,?_⟩
      · exact le_trans (le_trans hct hc) (right_le_combine m (d.nonnegative x y))
      · exact le_trans (le_trans hlt hl) (by simp)
    · refine ⟨y :: r,List.nodup_cons.mpr ⟨hx,hn⟩,he,?_,by simpa using hl⟩
      exact combine_mono m le_rfl hc

/-- A finite route is a nodup list of successors, excluding its start. -/
abbrev SimpleRoute (x y : X) :=
  {l : {l : List X // l.Nodup} // x ∉ l.val ∧ finish x l.val = y}

instance simpleRouteFintype [Fintype X] (x y : X) : Fintype (SimpleRoute x y) := inferInstance

instance simpleRouteNonempty (x y : X) : Nonempty (SimpleRoute x y) := by
  classical
  by_cases h : x = y
  · subst y; exact ⟨⟨⟨[],by simp⟩,by simp [finish]⟩⟩
  · exact ⟨⟨⟨[y],by simp⟩,by simpa [finish] using h⟩⟩

theorem route_length_bound [Fintype X] {x y : X} (p : SimpleRoute x y) :
    p.val.val.length ≤ Fintype.card X - 1 := by
  have hn : (x :: p.val.val).Nodup := List.nodup_cons.mpr ⟨p.property.1,p.val.property⟩
  have h := hn.length_le_card
  simp only [List.length_cons] at h
  omega

def routeCosts [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) : Finset ℚ :=
  Finset.univ.image (fun p : SimpleRoute x y => cost m d x p.val.val)

theorem routeCosts_nonempty [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    (routeCosts m d x y).Nonempty := by
  obtain ⟨p⟩ := simpleRouteNonempty x y
  exact ⟨cost m d x p.val.val,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

def distance [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) : ℚ :=
  (routeCosts m d x y).min' (routeCosts_nonempty m d x y)

theorem distance_attained [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    ∃ p : SimpleRoute x y, cost m d x p.val.val = distance m d x y := by
  have hm := (routeCosts m d x y).min'_mem (routeCosts_nonempty m d x y)
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm
  exact ⟨p,he⟩

/-- Selection is made from the proved nonempty finite argmin. No naturality
of this chosen witness is claimed; the minimum value is choice-independent. -/
def minimizingRoute [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    SimpleRoute x y := Classical.choose (distance_attained m d x y)

theorem minimizingRoute_spec [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    cost m d x (minimizingRoute m d x y).val.val = distance m d x y :=
  Classical.choose_spec (distance_attained m d x y)

theorem distance_le_route [Fintype X] (m : Mode) (d : Dissimilarity X)
    {x y : X} (p : SimpleRoute x y) : distance m d x y ≤ cost m d x p.val.val := by
  exact (routeCosts m d x y).min'_le _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)

theorem distance_le_walk [Fintype X] (m : Mode) (d : Dissimilarity X) (x : X) (l : List X) :
    distance m d x (finish x l) ≤ cost m d x l := by
  obtain ⟨r,hn,he,hc,hl⟩ := erase_loops_exists m d l x
  let p : SimpleRoute x (finish x l) := ⟨⟨r,(List.nodup_cons.mp hn).2⟩,
    (List.nodup_cons.mp hn).1,he⟩
  exact le_trans (distance_le_route m d p) hc

theorem distance_nonnegative [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    0 ≤ distance m d x y := by
  obtain ⟨p,hp⟩ := distance_attained m d x y
  rw [← hp]; exact cost_nonnegative m d x p.val.val

theorem distance_diagonal [Fintype X] (m : Mode) (d : Dissimilarity X) (x : X) :
    distance m d x x = 0 :=
  le_antisymm (distance_le_walk m d x []) (distance_nonnegative m d x x)

theorem distance_le_input [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    distance m d x y ≤ d.dist x y := by
  simpa only [finish_cons,finish_nil,cost_cons,cost_nil,combine_zero m (d.nonnegative x y)]
    using distance_le_walk m d x [y]

/-- The successor-list of the reversed walk. -/
def backward : X → List X → List X
  | _, [] => []
  | x, y :: l => backward y l ++ [x]

theorem finish_backward (x : X) (l : List X) : finish (finish x l) (backward x l) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [backward,finish_cons,finish_append,ih,finish_nil]

theorem cost_backward (m : Mode) (d : Dissimilarity X) (x : X) (l : List X) :
    cost m d (finish x l) (backward x l) = cost m d x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [backward,finish_cons,cost_append,finish_backward,cost_cons,cost_nil]
    rw [ih,combine_zero m (d.nonnegative y x),d.symmetric y x]
    exact combine_comm m _ _

theorem distance_symmetric [Fintype X] (m : Mode) (d : Dissimilarity X) (x y : X) :
    distance m d x y = distance m d y x := by
  have reverseBound : ∀ a b, distance m d a b ≤ distance m d b a := by
    intro a b
    obtain ⟨p,hp⟩ := distance_attained m d b a
    have h := distance_le_walk m d a (backward b p.val.val)
    have he := finish_backward b p.val.val
    rw [p.property.2] at he
    rw [he] at h
    have hc := cost_backward m d b p.val.val
    rw [p.property.2,hp] at hc
    exact le_trans h hc.le
  exact le_antisymm (reverseBound x y) (reverseBound y x)

theorem distance_triangle [Fintype X] (m : Mode) (d : Dissimilarity X) (x y z : X) :
    distance m d x z ≤ combine m (distance m d x y) (distance m d y z) := by
  obtain ⟨p,hp⟩ := distance_attained m d x y
  obtain ⟨q,hq⟩ := distance_attained m d y z
  have h := distance_le_walk m d x (p.val.val ++ q.val.val)
  rw [finish_append,p.property.2,q.property.2,cost_append,p.property.2,hp,hq] at h
  exact h

end
end SurrogatePackaging.PathCompletion
