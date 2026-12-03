import B3.PortFamily

/-! Elementary finite counting in the Std-only core. Exact finite enumerations
and a proved covering-list bound, not a supplied cardinal-bound certificate. -/
namespace B3.Counting
variable {A B : Type}

def Distinct : List A → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ Distinct xs

def removeFirst [DecidableEq A] (a : A) : List A → List A
  | [] => []
  | x::xs => if x = a then xs else x :: removeFirst a xs

theorem remove_length [DecidableEq A] (a : A) (xs : List A) (h : a ∈ xs) :
    (removeFirst a xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases he : x = a
    · simp [removeFirst,he]
    · have ht : a ∈ xs := by simpa [he,Ne.symm he] using h
      simp [removeFirst,he,ih ht,Nat.add_assoc]

theorem remove_survives [DecidableEq A] (a b : A) (xs : List A)
    (h : b ∈ xs) (hne : b ≠ a) : b ∈ removeFirst a xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases he : x = a
    · subst x
      simpa [removeFirst,hne] using h
    · rcases List.mem_cons.mp h with hh | ht
      · simpa [removeFirst,he] using (List.mem_cons.mpr (Or.inl hh) : b ∈ x::removeFirst a xs)
      · simpa [removeFirst,he] using List.mem_cons_of_mem x (ih ht)

/-- Pigeonhole/counting bound proved by deleting the head's occupied slot. -/
theorem length_le_cover [DecidableEq A] (xs ys : List A)
    (hd : Distinct xs) (hc : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := hc x (by simp)
    have hh := remove_length x ys hx
    have ht : ∀ z, z ∈ xs → z ∈ removeFirst x ys := by
      intro z hz
      apply remove_survives x z ys (hc z (by simp [hz]))
      intro he; subst z; exact hd.1 hz
    have hi := ih (removeFirst x ys) hd.2 ht
    simp only [List.length_cons]
    omega

theorem distinct_map (f : A → B) (hf : Function.Injective f) (xs : List A)
    (hd : Distinct xs) : Distinct (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hxy : y = x := hf he
      exact hd.1 (hxy ▸ hy)
    · exact ih hd.2

theorem distinct_append (xs ys : List A) (hx : Distinct xs) (hy : Distinct ys)
    (sep : ∀ z, z ∈ xs → z ∉ ys) : Distinct (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with ht | hr
      · exact hx.1 ht
      · exact sep x (by simp) hr
    · apply ih hx.2
      intro z hz
      exact sep z (by simp [hz])

def vectors : (n : Nat) → List (Ports.Vec n)
  | 0 => [.nil]
  | n+1 => (vectors n).map (fun x => .snoc x false) ++
      (vectors n).map (fun x => .snoc x true)

theorem vector_member (x : Ports.Vec n) : x ∈ vectors n := by
  induction x with
  | nil => simp [vectors]
  | snoc x b ih => cases b <;> simp [vectors,ih]

theorem vectors_length (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih => simp [vectors,ih,Nat.pow_succ,Nat.mul_two]

theorem vectors_distinct (n : Nat) : Distinct (vectors n) := by
  induction n with
  | zero => simp [vectors,Distinct]
  | succ n ih =>
    apply distinct_append
    · exact distinct_map _ (by intro x y h; cases h; rfl) _ ih
    · exact distinct_map _ (by intro x y h; cases h; rfl) _ ih
    · intro z hz hy
      obtain ⟨x,_,hx⟩ := List.mem_map.mp hz
      obtain ⟨y,_,hy⟩ := List.mem_map.mp hy
      have he := hx.trans hy.symm
      cases he

/-- Every finite bit string of length AT MOST w; length itself can carry data. -/
def strings : Nat → List (List Bool)
  | 0 => [[]]
  | w+1 => [[]] ++ (strings w).map (false::·) ++ (strings w).map (true::·)

def stringCapacity : Nat → Nat
  | 0 => 1
  | w+1 => 1 + 2 * stringCapacity w

theorem strings_length (w : Nat) : (strings w).length = stringCapacity w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [strings, stringCapacity, ih, Nat.two_mul]; omega

theorem stringCapacity_exact (w : Nat) : stringCapacity w + 1 = 2^(w+1) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [stringCapacity,Nat.pow_succ]
    omega

theorem stringCapacity_bound (w : Nat) : stringCapacity w ≤ 2^(w+1) := by
  have h := stringCapacity_exact w
  omega

theorem string_member (s : List Bool) (w : Nat) (h : s.length ≤ w) : s ∈ strings w := by
  induction w generalizing s with
  | zero =>
    cases s with
    | nil => simp [strings]
    | cons b s => simp at h
  | succ w ih =>
    cases s with
    | nil => simp [strings]
    | cons b s =>
      have ht : s.length ≤ w := by simpa using h
      have hm := ih s ht
      cases b <;> simp [strings,hm]

theorem string_member_bound (s : List Bool) (w : Nat) (h : s ∈ strings w) : s.length ≤ w := by
  induction w generalizing s with
  | zero => simpa [strings] using h
  | succ w ih =>
    simp only [strings,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
    rcases h with (he | ⟨t,ht,he⟩) | ⟨t,ht,he⟩
    · subst s; simp
    · subst s; have hh := ih t ht; simp only [List.length_cons]; omega
    · subst s; have hh := ih t ht; simp only [List.length_cons]; omega

def pairs (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem pairs_member (x : A) (y : B) (xs : List A) (ys : List B)
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys := by
  apply List.mem_flatMap.mpr
  exact ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem pairs_length (xs : List A) (ys : List B) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
      change (ys.map (fun y => (x, y)) ++ pairs xs ys).length = (x :: xs).length * ys.length
      simp only [List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.add_mul]
      simp [Nat.add_comm]

theorem image_count_bound [DecidableEq B] (f : Ports.Vec n → B)
    (hf : Function.Injective f) (catalogue : List B)
    (hc : ∀ x, f x ∈ catalogue) : 2^n ≤ catalogue.length := by
  have hd := distinct_map f hf (vectors n) (vectors_distinct n)
  have h := length_le_cover ((vectors n).map f) catalogue hd (by
    intro b hb
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hb
    simpa [←hx] using hc x)
  simpa [vectors_length] using h

end B3.Counting
