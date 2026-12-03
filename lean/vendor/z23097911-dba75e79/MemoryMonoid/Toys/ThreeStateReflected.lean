import MemoryMonoid.Toys.ThreeStateNoGo

namespace MemoryMonoid.Toys

private abbrev Triple := Nat × Nat × Nat

private def tripleValue (t : Triple) (i : Nat) : Nat :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

private def tripleComp (a b : Triple) : Triple :=
  (tripleValue a b.1,
    tripleValue a b.2.1,
    tripleValue a b.2.2)

private def eqMap (a b : Triple) : Bool := decide (a = b)
private def isIdem (a : Triple) : Bool := eqMap (tripleComp a a) a
private def allTriples : List Triple :=
  (List.range 3).flatMap fun a =>
    (List.range 3).flatMap fun b =>
      (List.range 3).map fun c => (a, b, c)
private def idemList : List Triple := allTriples.filter isIdem
private def pairSet (e f : Triple) : List Triple :=
  [(0, 1, 2), e, f, tripleComp e f, tripleComp f e]

private def idempotentChecker : Bool :=
  (allTriples.all fun e => isIdem e == idemList.contains e) &&
    decide (idemList.length = 10)

private def pairChecker : Bool :=
  idemList.all fun e => idemList.all fun f =>
    (pairSet e f).all fun x =>
      (pairSet e f).contains (tripleComp e x) &&
      (pairSet e f).contains (tripleComp f x) &&
      ((pairSet e f).all fun y =>
        (pairSet e f).contains (tripleComp y x)) &&
      eqMap (tripleComp x (tripleComp x x)) (tripleComp x x)

private theorem idempotentChecker_true : idempotentChecker = true := by decide
private theorem pairChecker_true : pairChecker = true := by decide

private def encode (L : Transformation (Fin 3)) : Triple :=
  ((L 0).val, (L 1).val, (L 2).val)

private def decode (t : Triple) : Transformation (Fin 3) :=
  fun i => ⟨tripleValue t i.val % 3, Nat.mod_lt _ (by omega)⟩

private theorem encode_mem_allTriples (L : Transformation (Fin 3)) :
    encode L ∈ allTriples := by
  simp only [encode, allTriples, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact ⟨(L 0).val, (L 0).isLt, (L 1).val, (L 1).isLt,
    (L 2).val, (L 2).isLt, rfl⟩

private theorem tripleValue_encode (L : Transformation (Fin 3)) (i : Fin 3) :
    tripleValue (encode L) i.val = (L i).val := by
  fin_cases i <;> rfl

private theorem decode_encode (L : Transformation (Fin 3)) :
    decode (encode L) = L := by
  funext i
  apply Fin.ext
  simp [decode, tripleValue_encode, Nat.mod_eq_of_lt (L i).isLt]

private theorem encode_decode_of_mem (t : Triple) (ht : t ∈ allTriples) :
    encode (decode t) = t := by
  obtain ⟨a, b, c⟩ := t
  simp only [allTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨a', ha', b', hb', c', hc', hEq⟩
  cases hEq
  simp [encode, decode, tripleValue, Nat.mod_eq_of_lt ha',
    Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc']

private theorem encode_comp (a b : Transformation (Fin 3)) :
    encode (Transformation.comp a b) = tripleComp (encode a) (encode b) := by
  apply Prod.ext
  · exact (tripleValue_encode a (b 0)).symm
  · apply Prod.ext
    · exact (tripleValue_encode a (b 1)).symm
    · exact (tripleValue_encode a (b 2)).symm

private theorem encode_injective : Function.Injective encode := by
  intro a b h
  rw [← decode_encode a, ← decode_encode b, h]

private theorem encode_idem_iff (L : Transformation (Fin 3)) :
    isIdem (encode L) = true ↔ Transformation.comp L L = L := by
  simp only [isIdem, eqMap, decide_eq_true_eq, ← encode_comp]
  exact encode_injective.eq_iff

private theorem idemList_exact (L : Transformation (Fin 3)) :
    encode L ∈ idemList ↔ Transformation.comp L L = L := by
  rw [idemList, List.mem_filter]
  exact ⟨fun h => (encode_idem_iff L).1 h.2,
    fun h => ⟨encode_mem_allTriples L, (encode_idem_iff L).2 h⟩⟩

private theorem idemList_card_ten : idemList.length = 10 := by
  have h := idempotentChecker_true
  simp only [idempotentChecker, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem pairChecker_sound
    (e f : Triple) (he : e ∈ idemList) (hf : f ∈ idemList)
    (x : Triple) (hx : x ∈ pairSet e f) :
    (∀ y ∈ pairSet e f, tripleComp y x ∈ pairSet e f) ∧
      tripleComp x (tripleComp x x) = tripleComp x x := by
  have hE := (List.all_eq_true.mp pairChecker_true) e he
  have hF := (List.all_eq_true.mp hE) f hf
  have hX := (List.all_eq_true.mp hF) x hx
  simp only [Bool.and_eq_true] at hX
  have hPower := hX.2
  have hAll := hX.1.2
  constructor
  · intro y hy
    exact List.contains_iff_mem.mp ((List.all_eq_true.mp hAll) y hy)
  · simpa only [eqMap, decide_eq_true_eq] using hPower

private def pairMonoid (e f : Transformation (Fin 3))
    (he : Transformation.comp e e = e)
    (hf : Transformation.comp f f = f) :
    TransformationMonoid (Fin 3) where
  Mem := fun L => encode L ∈ pairSet (encode e) (encode f)
  identity_mem := by
    simp [pairSet, encode, Transformation.identity]
  comp_mem := by
    intro a b ha hb
    have h := (pairChecker_sound (encode e) (encode f)
      ((idemList_exact e).2 he) ((idemList_exact f).2 hf)
      (encode a) ha).1 (encode b) hb
    simpa only [encode_comp] using h

private theorem pairMonoid_power
    (e f : Transformation (Fin 3))
    (he : Transformation.comp e e = e)
    (hf : Transformation.comp f f = f)
    (L : Transformation (Fin 3))
    (hL : (pairMonoid e f he hf).Mem L) :
    Transformation.iterate L 3 = Transformation.iterate L 2 := by
  have h := (pairChecker_sound (encode e) (encode f)
    ((idemList_exact e).2 he) ((idemList_exact f).2 hf)
    (encode L) hL).2
  have hReal : Transformation.comp L (Transformation.comp L L) =
      Transformation.comp L L := by
    apply encode_injective
    simpa only [encode_comp] using h
  simpa [Transformation.iterate, Transformation.comp] using hReal

/-- The actual 100-pair theorem: every monoid generated by two idempotents
on three states is aperiodic. -/
theorem all_three_state_idempotent_pairs_aperiodic
    (e f : Transformation (Fin 3))
    (he : Transformation.comp e e = e)
    (hf : Transformation.comp f f = f) :
    Aperiodic (GeneratedBy.monoid (fun L => L = e ∨ L = f)) := by
  let P := pairMonoid e f he hf
  have hGen : ∀ g, (g = e ∨ g = f) → P.Mem g := by
    intro g hg
    rcases hg with rfl | rfl
    · simp [P, pairMonoid, pairSet]
    · simp [P, pairMonoid, pairSet]
  have hSubset : ∀ {L}, GeneratedBy (fun g => g = e ∨ g = f) L →
      P.Mem L := GeneratedBy.subset_of_generators_subset P hGen
  intro L hL C
  have hRec : RecursAt L 2 1 := pairMonoid_power e f he hf L (hSubset hL)
  have hDvd : C.period ∣ 1 := certificate_period_dvd_of_recursAt C hRec
  exact Nat.dvd_one.mp hDvd

end MemoryMonoid.Toys
