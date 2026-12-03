import EffectiveReceipts.Effective.Kernel
import EffectiveReceipts.Closure

namespace EffectiveReceipts.Effective
open OracleCode

/-- A common bound certifies finitely many positive seed/rule executions.
It is an execution witness, not a decision procedure for nonmembership. -/
def succeeds (A : Oracle) (e x t : Nat) : Bool := (evalBounded A e x t).isSome

theorem succeeds_sound {A e x t} (h : succeeds A e x t=true) : x∈domain A e := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  exact ⟨t,y,hy⟩

theorem succeeds_complete {A e x} (h : x∈domain A e) : ∃t,succeeds A e x t=true := by
  obtain ⟨t,y,hy⟩ := h
  exact ⟨t,by simp [succeeds,hy]⟩

theorem succeeds_mono {A e x t u} (h : succeeds A e x t=true) (htu:t≤u) :
    succeeds A e x u=true := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  cases hr : run A t (codeOfIndex e) x with
  | pending s qs k => simp [evalBounded,output?,hr] at hy
  | done z qs k =>
      have hu := run_success_mono htu hr
      simp [succeeds,evalBounded,output?,hu]

def baseOracle (membership : Bool) (A : Oracle) : Oracle :=
  if membership then adaptOracle A (Nat.pair 1 0) else A

def seedTest (membership : Bool) (A : Oracle) (b r t : Nat) : Bool :=
  if membership then A (2*r+1) else succeeds A b r t

def seedSet (membership : Bool) (A : Oracle) (b : Nat) : Set Nat :=
  if membership then {r | A (2*r+1)=true} else domain A b

def presentedRules (membership : Bool) (A : Oracle) (g : Nat) : RuleSystem Nat :=
  fun F r => Nat.pair (Encoding.finiteSetCode F) r ∈ domain (baseOracle membership A) g

def tagOf (line : Nat) := (Nat.unpair line).1
def conclusionOf (line : Nat) := (Nat.unpair (Nat.unpair line).2).1
def maskOf (line : Nat) := (Nat.unpair (Nat.unpair line).2).2

def seedLine (r : Nat) := Nat.pair 0 (Nat.pair r 0)
def ruleLine (F : Finset Nat) (r : Nat) := Nat.pair 1 (Nat.pair r (Encoding.finiteSetCode F))

def lineValid (G : RuleSystem Nat) (B : Set Nat) (known : Finset Nat) (l : Nat) : Prop :=
  (tagOf l=0 ∧ maskOf l=0 ∧ conclusionOf l∈B) ∨
  (tagOf l=1 ∧ Encoding.maskDecode (maskOf l)⊆known ∧
    G (Encoding.maskDecode (maskOf l)) (conclusionOf l))

def conclude : Finset Nat → List Nat → Finset Nat
  | known,[] => known
  | known,l::ls => conclude (insert (conclusionOf l) known) ls

def validSequence (G : RuleSystem Nat) (B : Set Nat) : Finset Nat → List Nat → Prop
  | _,[] => True
  | known,l::ls => lineValid G B known l ∧ validSequence G B (insert (conclusionOf l) known) ls

def checkLine (membership : Bool) (A : Oracle) (g b t : Nat)
    (known : Finset Nat) (l : Nat) : Option (Finset Nat) :=
  if tagOf l=0 ∧ maskOf l=0 then
    if seedTest membership A b (conclusionOf l) t then some (insert (conclusionOf l) known) else none
  else if tagOf l=1 ∧ Encoding.maskDecode (maskOf l) ⊆ known then
    if succeeds (baseOracle membership A) g (Nat.pair (maskOf l) (conclusionOf l)) t
      then some (insert (conclusionOf l) known) else none
  else none

def runLines (membership : Bool) (A : Oracle) (g b t : Nat) : Finset Nat → List Nat → Option (Finset Nat)
  | known,[] => some known
  | known,l::ls => (checkLine membership A g b t known l).bind
      (fun next => runLines membership A g b t next ls)

def checkCertificate (membership : Bool) (A : Oracle) (g b d r : Nat) : Bool :=
  let (fuel,stream) := Nat.unpair d
  match runLines membership A g b fuel ∅ (Encoding.listDecode stream) with
  | none => false
  | some known => decide (r∈known)

def certificateCode (fuel : Nat) (lines : List Nat) :=
  Nat.pair fuel (Encoding.listCode lines)

theorem seedTest_sound {m A b r t} (h : seedTest m A b r t=true) : r∈seedSet m A b := by
  cases m with
  | false => exact succeeds_sound (by simpa [seedTest] using h)
  | true => simpa [seedTest, seedSet] using h

theorem seedTest_complete {m A b r} (h : r∈seedSet m A b) : ∃t,seedTest m A b r t=true := by
  cases m with
  | false =>
      obtain ⟨t, ht⟩ := succeeds_complete h
      exact ⟨t, by simpa [seedTest] using ht⟩
  | true => exact ⟨0, by simpa [seedTest, seedSet] using h⟩

theorem seedTest_mono {m A b r t u} (h : seedTest m A b r t=true) (htu:t≤u) :
    seedTest m A b r u=true := by
  cases m with
  | false =>
      simpa [seedTest] using succeeds_mono (A := A) (e := b) (x := r) h htu
  | true => simpa [seedTest] using h

theorem conclude_contains (known : Finset Nat) (ls : List Nat) : known⊆conclude known ls := by
  induction ls generalizing known with
  | nil => exact fun _ h => h
  | cons l ls ih => exact Finset.Subset.trans (Finset.subset_insert _ _) (ih _)

theorem conclude_mono {S T : Finset Nat} (h:S⊆T) (ls:List Nat) : conclude S ls⊆conclude T ls := by
  induction ls generalizing S T with
  | nil => exact h
  | cons l ls ih => exact ih (Finset.insert_subset_insert _ h)

theorem conclude_append (S : Finset Nat) (xs ys : List Nat) :
    conclude S (xs++ys)=conclude (conclude S xs) ys := by
  induction xs generalizing S <;> simp_all [conclude]

theorem validSequence_mono {G B S T ls} (hST:S⊆T) (h:validSequence G B S ls) :
    validSequence G B T ls := by
  induction ls generalizing S T with
  | nil => trivial
  | cons l ls ih =>
      rcases h with ⟨hl,ht⟩
      constructor
      · rcases hl with hs|⟨h1,hF,hG⟩
        · exact Or.inl hs
        · exact Or.inr ⟨h1,Finset.Subset.trans hF hST,hG⟩
      · exact ih (Finset.insert_subset_insert _ hST) ht

theorem validSequence_append {G B S xs ys} :
    validSequence G B S (xs++ys) ↔
      validSequence G B S xs ∧ validSequence G B (conclude S xs) ys := by
  induction xs generalizing S <;> simp_all [validSequence,conclude,and_assoc]

theorem validSequence_sound {G B S ls} (h:validSequence G B S ls)
    (hS:∀r∈S,Derivable G B r) : ∀r∈conclude S ls,Derivable G B r := by
  induction ls generalizing S with
  | nil => exact hS
  | cons l ls ih =>
      rcases h with ⟨hl,ht⟩
      have hc : Derivable G B (conclusionOf l) := by
        rcases hl with ⟨_,_,hb⟩|⟨_,hF,hG⟩
        · exact derivable_seed hb
        · exact derivable_rule _ _ hG (fun x hx=>hS x (hF hx))
      apply ih ht
      intro r hr
      rcases Finset.mem_insert.mp hr with he|hs
      · simpa [he] using hc
      · exact hS r hs

theorem valid_flatten {G B} (pieces : List (List Nat))
    (h : ∀p∈pieces,validSequence G B ∅ p) :
    validSequence G B ∅ pieces.flatten := by
  induction pieces with
  | nil => trivial
  | cons p ps ih =>
      rw [List.flatten_cons,validSequence_append]
      exact ⟨h p (by simp),validSequence_mono (Finset.empty_subset _)
        (ih (fun x hx=>h x (by simp [hx])))⟩

theorem conclude_piece (pieces : List (List Nat)) (p : List Nat) (hp : p∈pieces) :
    conclude ∅ p ⊆ conclude ∅ pieces.flatten := by
  induction pieces with
  | nil => simp at hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [List.flatten_cons,conclude_append]
        exact conclude_contains _ _
      · rw [List.flatten_cons,conclude_append]
        exact Finset.Subset.trans (ih htail)
          (conclude_mono (Finset.empty_subset _) qs.flatten)

/-- Every semantic finite tree has a finite postorder proof list. This is an
existence conversion between finite witnesses, not the uniform enumerator. -/
theorem derivable_has_sequence {G B r} (h:Derivable G B r) :
    ∃ls,validSequence G B ∅ ls ∧ r∈conclude ∅ ls := by
  classical
  rcases h with ⟨d⟩
  induction d with
  | seed r hb =>
      exact ⟨[seedLine r],by simp [validSequence,lineValid,seedLine,tagOf,maskOf,conclusionOf,hb],
        by simp [conclude,seedLine,conclusionOf]⟩
  | rule F r hG children ih =>
      choose seq valid hit using ih
      let pieces := F.attach.toList.map seq
      let ls := pieces.flatten
      have hls : validSequence G B ∅ ls := by
        apply valid_flatten
        intro p hp
        rcases List.mem_map.mp hp with ⟨x,hx,rfl⟩
        exact valid x
      have hF : F⊆conclude ∅ ls := by
        intro x hx
        have hp : seq ⟨x,hx⟩∈pieces := by simp [pieces]
        exact conclude_piece pieces (seq ⟨x,hx⟩) hp (hit ⟨x,hx⟩)
      refine ⟨ls++[ruleLine F r],?_,?_⟩
      · rw [validSequence_append]
        refine ⟨hls,?_,trivial⟩
        apply Or.inr
        simpa [ruleLine,tagOf,maskOf,conclusionOf,Encoding.maskDecode_finiteSetCode]
          using And.intro hF hG
      · simp [conclude_append,conclude,ruleLine,conclusionOf]

theorem checkLine_sound {m A g b t S l T}
    (h:checkLine m A g b t S l=some T) :
    T=insert (conclusionOf l) S ∧
    lineValid (presentedRules m A g) (seedSet m A b) S l := by
  unfold checkLine at h
  split_ifs at h with hs hst hr hrt <;> try contradiction
  · cases h
    exact ⟨rfl,Or.inl ⟨hs.1,hs.2,seedTest_sound hst⟩⟩
  · cases h
    refine ⟨rfl,Or.inr ⟨hr.1,hr.2,?_⟩⟩
    simpa [presentedRules,Encoding.finiteSetCode_maskDecode] using succeeds_sound hrt

theorem runLines_sound {m A g b t S ls T}
    (h:runLines m A g b t S ls=some T) :
    T=conclude S ls ∧ validSequence (presentedRules m A g) (seedSet m A b) S ls := by
  induction ls generalizing S T with
  | nil => simpa [runLines,conclude,validSequence] using h.symm
  | cons l ls ih =>
      rcases Option.bind_eq_some_iff.mp h with ⟨U,hu,ht⟩
      obtain ⟨rfl,hl⟩ := checkLine_sound hu
      obtain ⟨rfl,hls⟩ := ih ht
      exact ⟨rfl,hl,hls⟩

theorem checkLine_mono {m A g b t u S l T}
    (h:checkLine m A g b t S l=some T) (htu:t≤u) :
    checkLine m A g b u S l=some T := by
  unfold checkLine at h ⊢
  split_ifs at h with hs hst hr hrt <;> try contradiction
  · simpa [hs,seedTest_mono hst htu] using h
  · simpa [hs,hr,succeeds_mono hrt htu] using h

theorem runLines_mono {m A g b t u S ls T}
    (h:runLines m A g b t S ls=some T) (htu:t≤u) :
    runLines m A g b u S ls=some T := by
  induction ls generalizing S with
  | nil => exact h
  | cons l ls ih =>
      rcases Option.bind_eq_some_iff.mp h with ⟨U,hu,ht⟩
      exact Option.bind_eq_some_iff.mpr ⟨U,checkLine_mono hu htu,ih ht⟩

theorem checkLine_complete {m A g b S l}
    (h:lineValid (presentedRules m A g) (seedSet m A b) S l) :
    ∃t,checkLine m A g b t S l=some (insert (conclusionOf l) S) := by
  rcases h with ⟨h0,hm,hb⟩|⟨h1,hF,hG⟩
  · obtain ⟨t,ht⟩ := seedTest_complete hb
    exact ⟨t,by simp [checkLine,h0,hm,ht]⟩
  · obtain ⟨t,ht⟩ := succeeds_complete (by simpa [presentedRules,Encoding.finiteSetCode_maskDecode] using hG)
    exact ⟨t,by simp [checkLine,h1,hF,ht]⟩

theorem runLines_complete {m A g b S ls}
    (h:validSequence (presentedRules m A g) (seedSet m A b) S ls) :
    ∃t,runLines m A g b t S ls=some (conclude S ls) := by
  induction ls generalizing S with
  | nil => exact ⟨0,rfl⟩
  | cons l ls ih =>
      obtain ⟨t,ht⟩ := checkLine_complete h.1
      obtain ⟨u,hu⟩ := ih h.2
      exact ⟨max t u,by simp [runLines,checkLine_mono ht (le_max_left t u),
        runLines_mono hu (le_max_right t u),conclude]⟩

theorem checker_iff_derivable (membership : Bool) (A : Oracle) (g b r : Nat) :
    (∃d,checkCertificate membership A g b d r=true) ↔
      Derivable (presentedRules membership A g) (seedSet membership A b) r := by
  constructor
  · rintro ⟨d,hd⟩
    unfold checkCertificate at hd
    cases hr : runLines membership A g b (Nat.unpair d).1 ∅
        (Encoding.listDecode (Nat.unpair d).2) with
    | none => simp [hr] at hd
    | some S =>
        have hmem : r∈S := by simpa [hr] using hd
        obtain ⟨rfl,hv⟩ := runLines_sound hr
        exact validSequence_sound hv (by simp) r hmem
  · intro h
    obtain ⟨ls,hv,hr⟩ := derivable_has_sequence h
    obtain ⟨t,ht⟩ := runLines_complete hv
    exact ⟨certificateCode t ls,by simp [checkCertificate,certificateCode,
      Encoding.listDecode_listCode,ht,hr]⟩

end EffectiveReceipts.Effective
