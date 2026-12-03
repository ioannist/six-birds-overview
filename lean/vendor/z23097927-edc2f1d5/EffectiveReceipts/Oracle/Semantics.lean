import EffectiveReceipts.Oracle.Machine
import EffectiveReceipts.Encoding.Effective
import Mathlib.Computability.RecursiveIn
import Mathlib.Computability.PartrecCode

namespace EffectiveReceipts.OracleCode
open Part

/-- Compositional partial semantics; same constructor order as the pinned
RecursiveIn, including sequential (not parallel) unbounded minimization. -/
def sem (A : Oracle) : Code → Nat → Part Nat
  | .zero, _ => Part.some 0
  | .succ, x => Part.some (x+1)
  | .left, x => Part.some (Nat.unpair x).1
  | .right, x => Part.some (Nat.unpair x).2
  | .ask, x => Part.some (bit (A x))
  | .pair f g, x => (sem A f x).bind fun a => (sem A g x).map (Nat.pair a)
  | .comp f g, x => (sem A g x).bind (sem A f)
  | .prec f g, x =>
      let (a,n) := Nat.unpair x
      Nat.rec (sem A f a) (fun i v => v.bind fun z => sem A g (Nat.pair a (Nat.pair i z))) n
  | .mu f, x => Nat.rfind (fun k => (sem A f (Nat.pair x k)).map (fun z => decide (z=0)))

def characteristic (A : Oracle) : Nat → Part Nat := fun x => Part.some (bit (A x))

@[simp] theorem sem_ident (A : Oracle) (x : Nat) : sem A ident x = Part.some x := by
  simp [sem,ident]

@[simp] theorem sem_constant (A : Oracle) (n x : Nat) : sem A (constant n) x = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constant,sem,ih]

@[simp] theorem sem_quote (A : Oracle) (n x : Nat) : sem A (quote n) x = Part.some n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | n
      · rw [quote.eq_def]
        rfl
      · rw [quote.eq_def]
        simp [sem]
      · have hl : (Nat.unpair (n+2)).1 < n+2 := Nat.unpair_lt (by omega)
        have hr : (Nat.unpair (n+2)).2 < n+2 := by
          have hsum := Nat.unpair_add_le (n+2)
          have hp := Nat.pair_unpair (n+2)
          by_contra hge
          have he : (Nat.unpair (n+2)).2=n+2 := by omega
          have hz : (Nat.unpair (n+2)).1=0 := by omega
          rw [he,hz] at hp
          simp [Nat.pair] at hp
        rw [quote.eq_def]
        simp [sem, ih _ hl, ih _ hr]

@[simp] theorem sem_nowhere (A : Oracle) (x : Nat) : sem A nowhere x = Part.none := by
  apply Part.ext
  intro y
  simp [nowhere,sem,Nat.mem_rfind,sem_constant]

/- Finite big-step witnesses. Recursive and search prefixes are finite proof
objects; a missing earlier search result cannot be skipped. -/
inductive SearchPrefix (A : Oracle) (f : Code) (a : Nat) : Nat → Prop where
  | zero : SearchPrefix A f a 0
  | succ {k v} : SearchPrefix A f a k → v ∈ sem A f (Nat.pair a k) →
      v ≠ 0 → SearchPrefix A f a (k+1)

inductive Evaluates (A : Oracle) : Code → Nat → Nat → Prop where
    | zero (x) : Evaluates A .zero x 0
    | succ (x) : Evaluates A .succ x (x+1)
    | left (x) : Evaluates A .left x (Nat.unpair x).1
    | right (x) : Evaluates A .right x (Nat.unpair x).2
    | ask (x) : Evaluates A .ask x (bit (A x))
    | pair {f g x a b} : Evaluates A f x a → Evaluates A g x b →
        Evaluates A (.pair f g) x (Nat.pair a b)
    | comp {f g x a b} : Evaluates A g x a → Evaluates A f a b →
        Evaluates A (.comp f g) x b
    | prec_zero {f g a v} : Evaluates A f a v → Evaluates A (.prec f g) (Nat.pair a 0) v
    | prec_succ {f g a n v w} : Evaluates A (.prec f g) (Nat.pair a n) v →
        Evaluates A g (Nat.pair a (Nat.pair n v)) w →
        Evaluates A (.prec f g) (Nat.pair a (n+1)) w
  | search {f a k} : SearchPrefix A f a k → Evaluates A f (Nat.pair a k) 0 →
      Evaluates A (.mu f) a k

theorem prefix_sound {A f a n} (h : SearchPrefix A f a n) :
    ∀ k<n, ∃v, v ∈ sem A f (Nat.pair a k) ∧ v≠0 := by
  induction h with
  | zero => intro k hk; omega
  | @succ k v hp hf hn ihp =>
      intro j hj
      by_cases he : j=k
      · subst j; exact ⟨v, hf, hn⟩
      · exact ihp j (by omega)

theorem evaluates_sound {A p x y} (h : Evaluates A p x y) : y ∈ sem A p x := by
    induction h with
    | zero | succ | left | right | ask => simp [sem]
    | pair hf hg ihf ihg =>
        exact Part.mem_bind_iff.mpr ⟨_, ihf,
          (Part.mem_map_iff _).mpr ⟨_, ihg, rfl⟩⟩
    | comp hg hf ihg ihf => exact Part.mem_bind_iff.mpr ⟨_, ihg, ihf⟩
    | prec_zero hf ihf => simpa [sem] using ihf
    | prec_succ hp hg ihp ihg =>
        simpa [sem] using Part.mem_bind_iff.mpr ⟨_, ihp, ihg⟩
    | search hp hf ihf =>
        apply Nat.mem_rfind.mpr
        constructor
        · exact (Part.mem_map_iff _).mpr ⟨0, ihf, by simp⟩
        · intro k hk
          obtain ⟨v,hv,hne⟩ := prefix_sound hp k hk
          exact (Part.mem_map_iff _).mpr ⟨v,hv,by simp [hne]⟩

/-- The converse constructs finite trees from the compositional partial result.
Classical choice selects finitely many existing witnesses; it is NOT the index compiler. -/
theorem evaluates_complete (A : Oracle) (p : Code) : ∀x y,
    y ∈ sem A p x → Evaluates A p x y := by
  induction p with
  | zero =>
      intro x y h
      have hy : y=0 := by simpa [sem] using h
      subst y
      exact Evaluates.zero x
  | succ =>
      intro x y h
      have hy : y=x+1 := by simpa [sem] using h
      subst y
      exact Evaluates.succ x
  | left =>
      intro x y h
      have hy : y=(Nat.unpair x).1 := by simpa [sem] using h
      subst y
      exact Evaluates.left x
  | right =>
      intro x y h
      have hy : y=(Nat.unpair x).2 := by simpa [sem] using h
      subst y
      exact Evaluates.right x
  | ask =>
      intro x y h
      have hy : y=bit (A x) := by simpa [sem] using h
      subst y
      exact Evaluates.ask x
  | pair f g ihf ihg =>
      intro x y h
      rcases Part.mem_bind_iff.mp h with ⟨a,ha,h⟩
      rcases (Part.mem_map_iff _).mp h with ⟨b,hb,rfl⟩
      exact .pair (ihf x a ha) (ihg x b hb)
  | comp f g ihf ihg =>
      intro x y h
      rcases Part.mem_bind_iff.mp h with ⟨a,ha,hb⟩
      exact .comp (ihg x a ha) (ihf a y hb)
  | prec f g ihf ihg =>
      intro x y h
      let a := (Nat.unpair x).1
      let n := (Nat.unpair x).2
      have hx : Nat.pair a n = x := Nat.pair_unpair x
      rw [←hx] at h ⊢
      have go : ∀ n y, y ∈ sem A (.prec f g) (Nat.pair a n) →
          Evaluates A (.prec f g) (Nat.pair a n) y := by
        intro n
        induction n with
        | zero =>
            intro y hy
            exact .prec_zero (ihf a y (by simpa [sem] using hy))
        | succ n ihn =>
            intro y hy
            have hy' : y ∈ (sem A (.prec f g) (Nat.pair a n)).bind
                (fun z => sem A g (Nat.pair a (Nat.pair n z))) := by
              simpa [sem] using hy
            rcases Part.mem_bind_iff.mp hy' with ⟨v, hv, hw⟩
            exact .prec_succ (ihn v hv) (ihg _ _ hw)
      exact go n y h
  | mu f ih =>
      intro a k h
      obtain ⟨hk,hm⟩ := Nat.mem_rfind.mp h
      have hit : Evaluates A f (Nat.pair a k) 0 := by
        rcases (Part.mem_map_iff _).mp hk with ⟨v,hv,he⟩
        have hv0 : v=0 := by simpa using he
        exact hv0 ▸ ih _ _ hv
      have pre : SearchPrefix A f a k := by
        have build : ∀n≤k, SearchPrefix A f a n := by
          intro n hn
          induction n with
          | zero => exact .zero
          | succ n ihp =>
              have hnk : n < k := by omega
              rcases (Part.mem_map_iff _).mp (hm hnk) with ⟨v,hv,hv0⟩
              exact .succ (ihp (by omega)) hv (by simpa using hv0)
        exact build k le_rfl
      exact .search pre hit

theorem evaluates_iff_sem {A p x y} : Evaluates A p x y ↔ y ∈ sem A p x :=
  ⟨evaluates_sound,evaluates_complete A p x y⟩

theorem evaluates_unique {A p x y z} (hy : Evaluates A p x y) (hz : Evaluates A p x z) : y=z :=
  Part.mem_unique (evaluates_sound hy) (evaluates_sound hz)

end EffectiveReceipts.OracleCode
