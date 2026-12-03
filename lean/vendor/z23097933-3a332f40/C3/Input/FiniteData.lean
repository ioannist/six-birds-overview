import C3.Input.C2
import C3.Boundary.Table
namespace C3.Input.FiniteData
open C3.Boundary.Views

structure Cell where
 target:Nat
 weight:Nat
 deriving DecidableEq,Repr
structure Row where
 state:Nat
 move:C2.Move
 denominator:Nat
 cells:List Cell
 deriving DecidableEq,Repr

def cellOK (n:Nat) (c:Cell) : Bool := decide (c.target<n ∧ 0<c.weight)
def rowOK (n:Nat) (r:Row) : Bool :=
  decide (r.state<n ∧ 0<r.denominator) && r.cells.all (cellOK n) &&
  decide ((r.cells.map Cell.weight).sum=r.denominator) && decide (r.cells≠[])

structure Initial where
 denominator:Nat
 cells:List Cell
 deriving DecidableEq,Repr

def initialOK (n:Nat) (r:Initial) : Bool :=
  decide (0<r.denominator) && r.cells.all (cellOK n) &&
  decide ((r.cells.map Cell.weight).sum=r.denominator) && decide (r.cells≠[])

def mixedCode (v:List Nat) : Nat :=
  (v.zip [9,5,2,2,1,3,3,3,2,7,2,81,41,5,14,2,2,2,111]).foldl
    (fun acc pair=>acc*pair.2+pair.1) 0

def indexKeys (rows:List Row) := rows.map (fun r=>(r.state,r.move))

def menuExact (ss:List C2.Live) (rows:List Row) : Bool :=
  (ss.zipIdx).all (fun si=>[C2.Move.serve,C2.Move.wait].all (fun m=>
    decide (((si.2,m)∈indexKeys rows) ↔ C2.allowed (C2.schedulerView si.1) m=true)))

/-- The canonical menu-key enumeration, parameterized by its starting state index.
Generated certificates use this linear representation to avoid repeatedly scanning
the complete transition table while retaining the extensional `menuExact` contract. -/
def expectedKeysAt (start : Nat) (ss : List C2.Live) : List (Nat × C2.Move) :=
  (ss.zipIdx start).flatMap (fun si =>
    [C2.Move.serve, C2.Move.wait].filter
      (fun m => C2.allowed (C2.schedulerView si.1) m) |>.map (fun m => (si.2, m)))

def expectedKeys (ss : List C2.Live) : List (Nat × C2.Move) := expectedKeysAt 0 ss

theorem expectedKeysAt_append (start : Nat) (xs ys : List C2.Live) :
    expectedKeysAt start (xs ++ ys) =
      expectedKeysAt start xs ++ expectedKeysAt (start + xs.length) ys := by
  simp [expectedKeysAt, List.zipIdx_append]

theorem expectedKeys_spec (ss : List C2.Live) (si : C2.Live × Nat)
    (hsi : si ∈ ss.zipIdx) (m : C2.Move) :
    ((si.2, m) ∈ expectedKeys ss) ↔
      (m ∈ [C2.Move.serve, C2.Move.wait] ∧
       C2.allowed (C2.schedulerView si.1) m = true) := by
  simp only [expectedKeys, expectedKeysAt, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨sj, hsj, a, ⟨hma, hallowed⟩, hkey⟩
    have hsnd : sj.2 = si.2 := congrArg Prod.fst hkey
    have hmove : a = m := congrArg Prod.snd hkey
    subst a
    have hget := List.mk_mem_zipIdx_iff_getElem?.mp hsj
    have hget' := List.mk_mem_zipIdx_iff_getElem?.mp hsi
    rw [hsnd] at hget
    have hs : sj.1 = si.1 := Option.some.inj (hget.symm.trans hget')
    simpa [hs] using And.intro hma hallowed
  · rintro ⟨hm, hallowed⟩
    exact ⟨si, hsi, m, ⟨hm, hallowed⟩, rfl⟩

theorem menuExact_of_indexKeys_eq_expectedKeys (ss : List C2.Live) (rows : List Row)
    (h : indexKeys rows = expectedKeys ss) : menuExact ss rows = true := by
  simp only [menuExact, List.all_eq_true]
  intro si hsi
  simp only [decide_eq_true_eq]
  intro m hm
  rw [h]
  simpa [hm] using expectedKeys_spec ss si hsi m

theorem nodup_of_map_nodup {A B : Type} (f : A → B) (xs : List A)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      exact ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

def dataOK (ss:List C2.Live) (vs:List (List Nat)) (rows:List Row) (initial:Initial) : Bool :=
 decide (ss.map (fun s=>List.ofFn (C3.Input.C2.fields s))=vs) &&
 decide (ss.Nodup) && ss.all (fun s=>decide (s.fault=none)) &&
 rows.all (rowOK ss.length) && initialOK ss.length initial &&
 decide ((indexKeys rows).Nodup) && menuExact ss rows

 theorem C3_T1_data_row_mass (n:Nat) (r:Row) (h:rowOK n r=true) :
     (r.cells.map Cell.weight).sum=r.denominator := by
   simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
   tauto

 theorem C3_T1_data_row_targets (n:Nat) (r:Row) (h:rowOK n r=true) :
    ∀c∈r.cells,c.target<n ∧ 0<c.weight := by
   simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,cellOK] at h
   exact h.1.1.2

 theorem C3_T1_initial_mass (n:Nat) (r:Initial) (h:initialOK n r=true) :
    (r.cells.map Cell.weight).sum=r.denominator := by
   simp only [initialOK,Bool.and_eq_true,decide_eq_true_eq] at h
   tauto

 theorem C3_T1_literal_map_binding (ss:List C2.Live) (vs:List (List Nat))
    (rows:List Row) (initial:Initial) (h:dataOK ss vs rows initial=true) :
    ss.map (fun s=>List.ofFn (C3.Input.C2.fields s))=vs := by
   simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq] at h
   tauto
end C3.Input.FiniteData
