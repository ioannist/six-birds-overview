import TypedWhy.Determination
import TypedWhy.FiniteSearch
namespace TypedWhy
universe u v w

/-- Search on the actual finite domain; no output default even on an empty domain. -/
def reachedRepresentative {X : Type u} {B : Type v} [DecidableEq B]
    (F : FiniteCarrier X) (q : X → B) (y : Reached q) : {x : X // q x = y.val} := by
  match searchFinite F (fun x => q x = y.val) with
  | .found x hx => exact ⟨x,hx⟩
  | .absent hn =>
    apply False.elim
    obtain ⟨x,hx⟩ := y.property
    exact hn x hx

def factorOfConstancy {X : Type u} {B : Type v} {Y : Type w} [DecidableEq B]
    (F : FiniteCarrier X) (q : X → B) (h : X → Y) (hc : FiberConstant q h) :
    { f : Reached q → Y // ∀ x, f (toReached q x) = h x } := by
  refine ⟨fun y => h (reachedRepresentative F q y).val, ?_⟩
  intro x
  exact hc _ x (reachedRepresentative F q (toReached q x)).property

theorem factors_fiberConstant {X : Type u} {B : Type v} {Y : Type w}
    (q : X → B) (h : X → Y) : Factors q h → FiberConstant q h := by
  rintro ⟨f,hf⟩ x y he
  have hr : toReached q x = toReached q y := Subtype.ext he
  calc h x = f (toReached q x) := (hf x).symm
       _ = f (toReached q y) := congrArg f hr
       _ = h y := hf y

theorem factor_unique {X : Type u} {B : Type v} {Y : Type w}
    (q : X → B) (h : X → Y) (f g : Reached q → Y)
    (hf : ∀ x, f (toReached q x) = h x) (hg : ∀ x, g (toReached q x) = h x) : f = g := by
  funext y
  obtain ⟨x,hx⟩ := y.property
  have hy : toReached q x = y := Subtype.ext hx
  calc f y = f (toReached q x) := congrArg f hy.symm
       _ = h x := hf x
       _ = g (toReached q x) := (hg x).symm
       _ = g y := congrArg g hy

inductive FactorResult {X : Type u} {B : Type v} {Y : Type w}
    (q : X → B) (h : X → Y) : Type (max u v w) where
  | factor (value : Reached q → Y) (agrees : ∀ x, value (toReached q x) = h x)
  | split (witness : SplitPair q h)

def pairList {X : Type u} (F : FiniteCarrier X) : List (X × X) :=
  F.elements.flatMap (fun x => F.elements.map (fun y => (x,y)))

theorem pairList_complete {X : Type u} (F : FiniteCarrier X) (x y : X) :
    (x,y) ∈ pairList F := by
  apply List.mem_flatMap.mpr
  refine ⟨x,F.mem_elements x,?_⟩
  exact List.mem_map.mpr ⟨y,F.mem_elements y,rfl⟩

def findFactor {X : Type u} {B : Type v} {Y : Type w} [DecidableEq B] [DecidableEq Y]
    (F : FiniteCarrier X) (q : X → B) (h : X → Y) : FactorResult q h := by
  match searchList (fun z : X × X => q z.1 = q z.2 ∧ h z.1 ≠ h z.2) (pairList F) with
  | .found z _ hz => exact .split ⟨z.1,z.2,hz.1,hz.2⟩
  | .absent hn =>
    have hc : FiberConstant q h := by
      intro x y he
      by_cases hh : h x = h y
      · exact hh
      · exact False.elim (hn (x,y) (pairList_complete F x y) ⟨he,hh⟩)
    let f := factorOfConstancy F q h hc
    exact .factor f.val f.property

theorem split_excludes_factor {X : Type u} {B : Type v} {Y : Type w}
    {q : X → B} {h : X → Y} (s : SplitPair q h) : ¬ Factors q h := by
  intro f; exact s.split (factors_fiberConstant q h f s.left s.right s.same)

theorem TW_T2_factor {X : Type u} {B : Type v} {Y : Type w} [DecidableEq B] [DecidableEq Y]
    (F : FiniteCarrier X) (q : X → B) (h : X → Y) :
    (Factors q h ↔ FiberConstant q h) ∧
    (Factors q h ↔ ¬ Nonempty (SplitPair q h)) := by
  constructor
  · constructor
    · exact factors_fiberConstant q h
    · intro hc; let f := factorOfConstancy F q h hc; exact ⟨f.val,f.property⟩
  · constructor
    · intro hf hs; obtain ⟨s⟩ := hs; exact split_excludes_factor s hf
    · intro hn
      cases findFactor F q h with
      | factor f hf => exact ⟨f,hf⟩
      | split s => exact False.elim (hn ⟨s⟩)
end TypedWhy
