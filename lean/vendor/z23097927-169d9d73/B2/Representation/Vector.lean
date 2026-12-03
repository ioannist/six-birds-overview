import B2.Signature
import Lean.Elab.Tactic.Omega

/-! Small linked vectors. Runtime lookup actually traverses these constructors.
No library array-complexity assertion or specification call is used. -/
namespace B2.Stored

inductive V (α : Type) : Nat → Type where
  | nil : V α 0
  | cons {n : Nat} (head : α) (tail : V α n) : V α (n + 1)
  deriving DecidableEq, Repr

namespace V

def get : {n : Nat} → V α n → Fin n → α
  | _ + 1, .cons a _, ⟨0, _⟩ => a
  | _ + 1, .cons _ xs, ⟨j + 1, h⟩ => get xs ⟨j, by omega⟩

def tabulate : (n : Nat) → (Fin n → α) → V α n
  | 0, _ => .nil
  | n + 1, f => .cons (f 0) (tabulate n (fun i => f i.succ))

@[simp] theorem get_tabulate (n : Nat) (f : Fin n → α) (i : Fin n) :
    get (tabulate n f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [get, tabulate] using ih (fun j => f j.succ) j

def toList : {n : Nat} → V α n → List α
  | _, .nil => []
  | _, .cons a xs => a :: toList xs

@[simp] theorem length_toList {n : Nat} (xs : V α n) : xs.toList.length = n := by
  induction xs <;> simp_all [toList]

/-- Returned cost is the number of list heads actually visited. -/
def probe : {n : Nat} → V α n → Fin n → α × Nat
  | _ + 1, .cons a _, ⟨0, _⟩ => (a, 1)
  | _ + 1, .cons _ xs, ⟨j + 1, h⟩ =>
      let r := probe xs ⟨j, by omega⟩
      (r.1, r.2 + 1)

@[simp] theorem probe_value {n : Nat} (xs : V α n) (i : Fin n) :
    (probe xs i).1 = get xs i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [probe, get] using ih j

@[simp] theorem probe_cost {n : Nat} (xs : V α n) (i : Fin n) :
    (probe xs i).2 = i.val + 1 := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [probe, Nat.add_assoc] using congrArg (fun k => k + 1) (ih j)

/-- Read exactly n tokens; a suffix is returned, never silently discarded. -/
def parse : (n : Nat) → List Nat → Option (V Nat n × List Nat)
  | 0, xs => some (.nil, xs)
  | _ + 1, [] => none
  | n + 1, a :: xs => do
      let (v, rest) ← parse n xs
      pure (.cons a v, rest)

@[simp] theorem parse_toList {n : Nat} (v : V Nat n) (rest : List Nat) :
    parse n (v.toList ++ rest) = some (v, rest) := by
  induction v <;> simp_all [parse, toList]

@[simp] theorem parse_toList_nil {n : Nat} (v : V Nat n) :
    parse n v.toList = some (v, []) := by
  simpa using parse_toList v []

theorem parse_sound {n : Nat} {xs rest : List Nat} {v : V Nat n}
    (h : parse n xs = some (v, rest)) : xs = v.toList ++ rest := by
  induction n generalizing xs rest with
  | zero =>
    cases v
    simpa [parse, toList] using h
  | succ n ih =>
    cases xs with
    | nil => simp [parse] at h
    | cons a xs =>
      cases hp : parse n xs with
      | none => simp [parse, hp] at h
      | some pair =>
        rcases pair with ⟨w, tail⟩
        simp [parse, hp] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [toList] using congrArg (List.cons a) (ih hp)

def flatten : {r n : Nat} → V (V Nat n) r → List Nat
  | _, _, .nil => []
  | _, _, .cons row rows => row.toList ++ flatten rows

@[simp] theorem length_flatten {r n : Nat} (v : V (V Nat n) r) :
    v.flatten.length = r * n := by
  induction v <;> simp_all [flatten, Nat.succ_mul, Nat.add_comm]

def parseRows : (r n : Nat) → List Nat → Option (V (V Nat n) r × List Nat)
  | 0, _, xs => some (.nil, xs)
  | r + 1, n, xs => do
      let (row, tail) ← parse n xs
      let (rows, rest) ← parseRows r n tail
      pure (.cons row rows, rest)

@[simp] theorem parseRows_flatten {r n : Nat} (v : V (V Nat n) r) (rest : List Nat) :
    parseRows r n (v.flatten ++ rest) = some (v, rest) := by
  induction v <;> simp_all [parseRows, flatten, List.append_assoc]

@[simp] theorem parseRows_flatten_nil {r n : Nat} (v : V (V Nat n) r) :
    parseRows r n v.flatten = some (v, []) := by
  simpa using parseRows_flatten v []

theorem parseRows_sound {r n : Nat} {xs rest : List Nat} {v : V (V Nat n) r}
    (h : parseRows r n xs = some (v, rest)) : xs = v.flatten ++ rest := by
  induction r generalizing xs rest with
  | zero => cases v; simpa [parseRows, flatten] using h
  | succ r ih =>
    cases hr : parse n xs with
    | none => simp [parseRows, hr] at h
    | some pair =>
      rcases pair with ⟨row, tail⟩
      cases hrs : parseRows r n tail with
      | none => simp [parseRows, hr, hrs] at h
      | some pair =>
        rcases pair with ⟨rows, suffix⟩
        simp [parseRows, hr, hrs] at h
        rcases h with ⟨rfl, rfl⟩
        rw [parse_sound hr, ih hrs]
        simp [flatten, List.append_assoc]

end V
end B2.Stored
