import C2.Clocks.Walk

/-! Actual rooted-path joining. Paths are constructed from supplied edge
occurrences; neither consistency nor a potential is assumed as input. -/
namespace C2.Clocks
universe u
variable {V : Type u} [DecidableEq V] {g : List (Edge V)}

structure Forest (g : List (Edge V)) where
  root : V → V
  path : (v : V) → Walk g (root v) v

def Forest.value (f : Forest g) (v : V) : ℚ := (f.path v).weight

def Forest.empty (g : List (Edge V)) : Forest g := ⟨id,fun v=>.nil v⟩

def Forest.Good (f : Forest g) (e : Edge V) : Prop :=
  f.root e.src=f.root e.dst ∧ f.value e.dst=f.value e.src+e.weight

def Forest.connector (f : Forest g) (e : Edge V) (he : e∈g) :
    Walk g (f.root e.src) (f.root e.dst) :=
  (f.path e.src).append ((Walk.single (.forward e he)).append (f.path e.dst).reverse)

theorem Forest.connector_weight (f : Forest g) (e : Edge V) (he : e∈g) :
    (f.connector e he).weight=f.value e.src+e.weight-f.value e.dst := by
  simp [connector,Walk.weight_append,Walk.weight_reverse,Walk.single,Walk.weight,Step.weight,value]
  ring

def Forest.join (f : Forest g) (e : Edge V) (he : e∈g) : Forest g := by
  let nextRoot := fun z => if f.root z=f.root e.dst then f.root e.src else f.root z
  refine ⟨nextRoot,?_⟩
  intro z
  by_cases h : f.root z = f.root e.dst
  · exact ((f.connector e he).retarget h.symm).append (f.path z) |>.resrc (by simp [nextRoot,h])
  · exact (f.path z).resrc (by simp [nextRoot,h])

theorem Forest.join_root (f : Forest g) (e : Edge V) (he : e∈g) (z : V) :
    (f.join e he).root z = if f.root z=f.root e.dst then f.root e.src else f.root z := rfl

theorem Forest.join_value (f : Forest g) (e : Edge V) (he : e∈g) (z : V) :
    (f.join e he).value z = f.value z +
      if f.root z=f.root e.dst then f.value e.src+e.weight-f.value e.dst else 0 := by
  by_cases hz:f.root z=f.root e.dst
  · simp [join,value,hz,Walk.weight_resrc,Walk.weight_retarget,Walk.weight_append,connector_weight]
    ring
  · simp [join,value,hz,Walk.weight_resrc]

theorem Forest.join_good (f : Forest g) (e : Edge V) (he : e∈g)
    (different : f.root e.src ≠ f.root e.dst) : (f.join e he).Good e := by
  constructor
  · simp only [join_root]; simp [different]
  · simp only [join_value]; simp [different]

theorem Forest.join_preserves (f : Forest g) (e : Edge V) (he : e∈g)
    (a : Edge V) (ha : f.Good a) : (f.join e he).Good a := by
  rcases ha with ⟨hr,hv⟩
  constructor
  · simp only [join_root,hr]
  · simp only [join_value,hr]
    split <;> linarith

def Forest.conflict (f : Forest g) (e : Edge V) (he : e∈g)
    (same : f.root e.src=f.root e.dst)
    (bad : f.value e.dst ≠ f.value e.src+e.weight) : Obstruction g :=
  ⟨f.root e.src,(f.connector e he).retarget same.symm,by
    rw [Walk.weight_retarget,connector_weight]
    intro hz
    apply bad
    linarith⟩

structure Extension (f : Forest g) (e : Edge V) where
  next : Forest g
  new_good : next.Good e
  preserves : ∀ a, f.Good a → next.Good a

/-- Inspect one edge. Equal component roots either certify it or construct a
closed nonzero walk. Different roots are joined by an actual path. -/
def extend (f : Forest g) (e : Edge V) (he : e∈g) : Obstruction g ⊕ Extension f e :=
  if hs:f.root e.src=f.root e.dst then
    if hv:f.value e.dst=f.value e.src+e.weight then
      .inr ⟨f,⟨hs,hv⟩,fun _ h=>h⟩
    else .inl (f.conflict e he hs hv)
  else .inr ⟨f.join e he,f.join_good e he hs,f.join_preserves e he⟩

structure Processed (g : List (Edge V)) (f : Forest g) (es : List {e : Edge V // e∈g}) where
  next : Forest g
  preserves : ∀ a, f.Good a → next.Good a
  good : ∀ e, e∈es → next.Good e.val

/-- Structural recursion on the ACTUAL finite input constraint list. -/
def process (g : List (Edge V)) : (es : List {e : Edge V // e∈g}) →
    (f : Forest g) → Obstruction g ⊕ Processed g f es
  | [],f => .inr ⟨f,fun _ h=>h,by intro e h; simp at h⟩
  | e::es,f =>
    match extend f e.val e.property with
    | .inl o => .inl o
    | .inr first =>
      match process g es first.next with
      | .inl o => .inl o
      | .inr rest => .inr ⟨rest.next,
          fun a h=>rest.preserves a (first.preserves a h),by
            intro a ha
            rcases List.mem_cons.mp ha with h|h
            · subst a; exact rest.preserves e.val first.new_good
            · exact rest.good a h⟩

end C2.Clocks
