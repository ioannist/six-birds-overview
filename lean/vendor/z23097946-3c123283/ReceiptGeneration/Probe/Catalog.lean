import ReceiptGeneration.Probe.Postprocessing

namespace ReceiptGeneration.Probe

/-- Disjunction and multiplexing are compiled into the original not/and basis. -/
def disj (p q : Code .bit) : Code .bit := .neg (.conj (.neg p) (.neg q))
def mux (b p q : Code .bit) : Code .bit := disj (.conj b p) (.conj (.neg b) q)

theorem denote_mux (b p q : Code .bit) (z : Input) :
    denote (mux b p q) z = bif denote b z then denote p z else denote q z := by
  cases hb : denote b z <;> cases hp : denote p z <;> cases hq : denote q z <;>
    simp [mux,disj,denote,hb,hp,hq]

def compileOne (a b : Bool) : Code .bit := mux .«public» (.lit b) (.lit a)
def compileTwo (a b c d : Bool) : Code .bit :=
  mux .«public» (mux .sensorY (.lit d) (.lit c)) (mux .sensorY (.lit b) (.lit a))

def tableOne (a b t : Bool) : Bool := if t then b else a
def tableTwo (a b c d p y : Bool) : Bool :=
  if p then (if y then d else c) else (if y then b else a)

theorem compileOne_correct (a b : Bool) (z : Input) :
    denote (compileOne a b) z = tableOne a b (publicValue z) := by
  simp [compileOne,denote_mux,denote,tableOne]

theorem compileTwo_correct (a b c d : Bool) (z : Input) :
    denote (compileTwo a b c d) z = tableTwo a b c d (publicValue z) z.y := by
  cases hp : publicValue z <;> cases hy : z.y <;>
    simp [compileTwo, denote_mux, denote, tableTwo, hp, hy]

def bits : List Bool := [false,true]

def oldCatalog : List (Code .bit) :=
  bits.flatMap fun a => bits.map fun b => compileOne a b

def richCatalog : List (Code .bit) :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.map fun d => compileTwo a b c d

def bitCatalog (E : Environment) : List (Code .bit) :=
  if E.ySource.isSome then richCatalog else oldCatalog

def pairCatalog (E : Environment) : List (Code .pair) :=
  (bitCatalog E).flatMap fun p => (bitCatalog E).map fun q => Code.pair p q

theorem pairCatalog_length (E : Environment) :
    (pairCatalog E).length = (bitCatalog E).length * (bitCatalog E).length := by
  simp [pairCatalog]

theorem compileOne_mem (a b : Bool) : compileOne a b ∈ oldCatalog := by
  cases a <;> cases b <;> simp [oldCatalog,bits]

theorem compileTwo_mem (a b c d : Bool) : compileTwo a b c d ∈ richCatalog := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [richCatalog,bits]

theorem compileOne_allowed (E : Environment) (a b : Bool) :
    admitted E (compileOne a b) = true := by simp [compileOne,mux,disj,admitted]

theorem compileTwo_allowed (E : Environment) (a b c d : Bool)
    (h : E.ySource.isSome = true) : admitted E (compileTwo a b c d) = true := by
  simp [compileTwo,mux,disj,admitted,h]

def oldSection (p : Bool) : Input := ⟨p,false,false⟩
def richSection (p y : Bool) : Input := ⟨p,y,false⟩

theorem public_oldSection (p : Bool) : publicValue (oldSection p) = p := by
  cases p <;> rfl

theorem public_richSection (p y : Bool) : publicValue (richSection p y) = p := by
  cases p <;> rfl

/-- Complete finite synthesis from invariance, not from a preassigned code field. -/
theorem bit_synthesis (E : Environment) (f : Input → Bool)
    (inv : ∀ z z', Agree E z z' → f z = f z') :
    ∃ p ∈ bitCatalog E, admitted E p = true ∧ ∀ z, denote p z = f z := by
  cases he : E.ySource.isSome with
  | false =>
      let a := f (oldSection false)
      let b := f (oldSection true)
      refine ⟨compileOne a b,?_,compileOne_allowed E a b,?_⟩
      · simpa [bitCatalog,he] using compileOne_mem a b
      · intro z
        have hi : f (oldSection (publicValue z)) = f z :=
          inv _ _ ⟨public_oldSection _,by simp [he]⟩
        rw [compileOne_correct]
        rw [← hi]
        cases hq : publicValue z <;> rfl
  | true =>
      let a := f (richSection false false)
      let b := f (richSection false true)
      let c := f (richSection true false)
      let d := f (richSection true true)
      refine ⟨compileTwo a b c d,?_,compileTwo_allowed E a b c d he,?_⟩
      · simpa [bitCatalog,he] using compileTwo_mem a b c d
      · intro z
        have hi : f (richSection (publicValue z) z.y) = f z :=
          inv _ _ ⟨public_richSection _ _,fun _ => rfl⟩
        rw [compileTwo_correct,← hi]
        cases hq : publicValue z <;> cases hy : z.y <;> rfl

theorem RG_T9_coverage {E : Environment} {p : Code .bit} (d : Build E p) :
    ∃ q ∈ bitCatalog E, Nonempty (Build E q) ∧ ∀ z, denote q z = denote p z := by
  obtain ⟨q,hq,ha,he⟩ := bit_synthesis E (denote p) (fun z z' h => RG_T6_blind d z z' h)
  exact ⟨q,hq,⟨Build.ofAllowed E q ha⟩,he⟩

theorem bit_buildable_iff_invariant (E : Environment) (f : Input → Bool) :
    (∃ p : Code .bit, Nonempty (Build E p) ∧ ∀ z, denote p z = f z) ↔
    (∀ z z', Agree E z z' → f z = f z') := by
  constructor
  · rintro ⟨p,⟨d⟩,he⟩ z z' h
    rw [← he z,← he z']
    exact RG_T6_blind d z z' h
  · intro hi
    obtain ⟨p,_,ha,he⟩ := bit_synthesis E f hi
    exact ⟨p,⟨Build.ofAllowed E p ha⟩,he⟩

theorem pair_synthesis (E : Environment) (f : Input → Bool × Bool)
    (inv : ∀ z z', Agree E z z' → f z = f z') :
    ∃ p ∈ pairCatalog E, admitted E p = true ∧ ∀ z, denote p z = f z := by
  obtain ⟨p,hp,ap,ep⟩ := bit_synthesis E (fun z => (f z).1)
    (fun z z' h => congrArg Prod.fst (inv z z' h))
  obtain ⟨q,hq,aq,eq⟩ := bit_synthesis E (fun z => (f z).2)
    (fun z z' h => congrArg Prod.snd (inv z z' h))
  refine ⟨.pair p q,?_,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  · simp [admitted,ap,aq]
  · intro z
    exact Prod.ext (ep z) (eq z)

theorem pair_buildable_iff_invariant (E : Environment) (f : Input → Bool × Bool) :
    (∃ p : Code .pair, Nonempty (Build E p) ∧ ∀ z, denote p z = f z) ↔
    (∀ z z', Agree E z z' → f z = f z') := by
  constructor
  · rintro ⟨p,⟨d⟩,he⟩ z z' h
    rw [← he z,← he z']
    exact RG_T6_blind d z z' h
  · intro hi
    obtain ⟨p,_,ha,he⟩ := pair_synthesis E f hi
    exact ⟨p,⟨Build.ofAllowed E p ha⟩,he⟩

theorem bit_catalog_sound (E : Environment) (p : Code .bit) (hp : p ∈ bitCatalog E) :
    Nonempty (Build E p) := by
  by_cases hy : E.ySource.isSome = true
  · have h : p ∈ richCatalog := by simpa [bitCatalog,hy] using hp
    simp only [richCatalog,List.mem_flatMap,List.mem_map] at h
    obtain ⟨a,_,b,_,c,_,d,_,he⟩ := h
    subst p
    exact ⟨Build.ofAllowed E _ (compileTwo_allowed E a b c d hy)⟩
  · have h : p ∈ oldCatalog := by simpa [bitCatalog,hy] using hp
    simp only [oldCatalog,List.mem_flatMap,List.mem_map] at h
    obtain ⟨a,_,b,_,he⟩ := h
    subst p
    exact ⟨Build.ofAllowed E _ (compileOne_allowed E a b)⟩

theorem pair_catalog_sound (E : Environment) (p : Code .pair) (hp : p ∈ pairCatalog E) :
    Nonempty (Build E p) := by
  simp only [pairCatalog,List.mem_flatMap,List.mem_map] at hp
  obtain ⟨a,ha,b,hb,he⟩ := hp
  subst p
  obtain ⟨da⟩ := bit_catalog_sound E a ha
  obtain ⟨db⟩ := bit_catalog_sound E b hb
  exact ⟨Build.pair da db⟩

theorem old_catalog_size : oldCatalog.length = 4 := by decide
theorem rich_catalog_size : richCatalog.length = 16 := by decide

theorem catalog_sizes (E : Environment) :
    ((bitCatalog E).length,(pairCatalog E).length) =
      if E.ySource.isSome then (16,256) else (4,16) := by
  rw [pairCatalog_length]
  cases h : E.ySource.isSome
  · have hb : (bitCatalog E).length = 4 := by
      simp [bitCatalog, h, old_catalog_size]
    rw [hb]
    simp [h]
  · have hb : (bitCatalog E).length = 16 := by
      simp [bitCatalog, h, rich_catalog_size]
    rw [hb]
    simp [h]

end ReceiptGeneration.Probe
