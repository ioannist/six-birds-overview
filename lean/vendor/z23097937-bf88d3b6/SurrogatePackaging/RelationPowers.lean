import SurrogatePackaging.ScaleDiagram
import QuotientAtlas.Tolerance.ExactRecovery

/-! SPT-T1 path calculus. The auxiliary zero-step relation is equality ONLY;
no statement about a zero-factor matrix span is made. Positive powers use k>0. -/
namespace SurrogatePackaging

abbrev BinaryRelation (X : Type) := X → X → Prop

def relationComp {X : Type} (r s : BinaryRelation X) : BinaryRelation X :=
  fun x z => ∃ y, r x y ∧ s y z

theorem relationComp_assoc {X : Type} (r s t : BinaryRelation X) :
    relationComp (relationComp r s) t = relationComp r (relationComp s t) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨v, ⟨u, hxu, huv⟩, hvz⟩
    exact ⟨u, hxu, v, huv, hvz⟩
  · rintro ⟨u, hxu, ⟨v, huv, hvz⟩⟩
    exact ⟨v, ⟨u,hxu,huv⟩, hvz⟩

/-- Exact-length finite route, with intermediate vertices retained by constructors. -/
inductive Steps {X : Type} (r : BinaryRelation X) : ℕ → X → X → Prop
  | zero (x : X) : Steps r 0 x x
  | next {n : ℕ} {x y z : X} : Steps r n x y → r y z → Steps r (n+1) x z

namespace Steps
variable {X Y : Type} {r : BinaryRelation X} {s : BinaryRelation Y}

theorem zero_iff {x y : X} : Steps r 0 x y ↔ x = y := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact zero _

theorem one {x y : X} (h : r x y) : Steps r 1 x y := next (zero x) h

theorem one_iff {x y : X} : Steps r 1 x y ↔ r x y := by
  constructor
  · intro h
    cases h with
    | next hzero hedge =>
      cases hzero
      exact hedge
  · exact one

theorem append {m n : ℕ} {x y z : X}
    (p : Steps r m x y) (q : Steps r n y z) : Steps r (m+n) x z := by
  induction q with
  | zero => simpa using p
  | next q edge ih =>
    rw [Nat.add_succ]
    exact Steps.next (ih p) edge

theorem split {m n : ℕ} {x z : X} (p : Steps r (m+n) x z) :
    ∃ y, Steps r m x y ∧ Steps r n y z := by
  induction n generalizing z with
  | zero => exact ⟨z, by simpa using p, Steps.zero z⟩
  | succ n ih =>
    have p' : Steps r ((m+n)+1) x z := by
      rw [Nat.add_succ] at p
      exact p
    cases p' with
    | next before edge =>
      rcases ih before with ⟨y,hxy,hyz⟩
      exact ⟨y,hxy,Steps.next hyz edge⟩

theorem add_iff {m n : ℕ} {x z : X} :
    Steps r (m+n) x z ↔ ∃ y, Steps r m x y ∧ Steps r n y z :=
  ⟨split, fun ⟨_,p,q⟩ => append p q⟩

theorem map (f : X → Y) (hf : ∀ x y, r x y → s (f x) (f y))
    {n : ℕ} {x y : X} (p : Steps r n x y) : Steps s n (f x) (f y) := by
  induction p with
  | zero x => exact Steps.zero (f x)
  | next before edge ih => exact Steps.next ih (hf _ _ edge)

theorem self (T : Tolerance X) (n : ℕ) (x : X) : Steps T.r n x x := by
  induction n with
  | zero => exact Steps.zero x
  | succ n ih => exact Steps.next ih (T.refl x)

theorem reverse {T : Tolerance X} {n : ℕ} {x y : X}
    (p : Steps T.r n x y) : Steps T.r n y x := by
  induction p with
  | zero x => exact Steps.zero x
  | @next n x y z before edge ih =>
    simpa [Nat.add_comm] using Steps.append (Steps.one (T.symm edge)) ih

theorem pad {T : Tolerance X} {n : ℕ} {x y : X}
    (p : Steps T.r n x y) (extra : ℕ) : Steps T.r (n+extra) x y :=
  Steps.append p (Steps.self T extra y)

theorem monotone_length {T : Tolerance X} {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (p : Steps T.r m x y) : Steps T.r n x y := by
  have h := Steps.pad p (n-m)
  simpa [Nat.add_sub_of_le hmn] using h

theorem toP3Path {T : Tolerance X} {n : ℕ} {x y : X}
    (p : Steps T.r n x y) : QuotientAtlas.Tolerance.Path T x y := by
  induction p with
  | zero x => exact QuotientAtlas.Tolerance.Path.refl x
  | next before edge ih =>
    exact QuotientAtlas.Tolerance.Path.trans ih (QuotientAtlas.Tolerance.Path.edge edge)
end Steps

def positivePower {X : Type} (T : Tolerance X) (k : {k : ℕ // 0 < k}) : Tolerance X where
  r := Steps T.r k.val
  refl := Steps.self T k.val
  symm := Steps.reverse

theorem positivePower_one {X : Type} (T : Tolerance X) :
    positivePower T ⟨1, Nat.zero_lt_one⟩ = T :=
  Tolerance.ext (fun _ _ => Steps.one_iff)

theorem positivePower_nested {X : Type} (T : Tolerance X)
    (k l : {k : ℕ // 0 < k}) (h : k.val ≤ l.val) :
    ∀ x y, (positivePower T k).r x y → (positivePower T l).r x y := by
  intro x y hp
  exact Steps.monotone_length h hp

theorem power_add_comp {X : Type} (r : BinaryRelation X) (m n : ℕ) :
    Steps r (m+n) = relationComp (Steps r m) (Steps r n) := by
  funext x y
  exact propext Steps.add_iff

/-- Squaring a length-k relation means length 2*k, not k+1. -/
theorem power_square {X : Type} (r : BinaryRelation X) (k : ℕ) :
    Steps r (2*k) = relationComp (Steps r k) (Steps r k) := by
  simpa [two_mul] using power_add_comp r k k

/-- Threshold changes and path length have a joint monotonicity law, not equality. -/
theorem threshold_power_mono {X : Type} (d : Dissimilarity X)
    {e t : Scale} (het : e.val ≤ t.val) {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (p : Steps (d.threshold e).r m x y) : Steps (d.threshold t).r n x y := by
  have hp : Steps (d.threshold t).r m x y :=
    Steps.map (fun x => x) (d.threshold_nested het) p
  exact Steps.monotone_length hmn hp

/-- Re-express the imported P3 path as a finite exact-length route. -/
theorem p3Path_has_steps {X : Type} {T : Tolerance X} {x y : X}
    (p : QuotientAtlas.Tolerance.Path T x y) : ∃ n, Steps T.r n x y := by
  induction p with
  | refl x => exact ⟨0, Steps.zero x⟩
  | edge h => exact ⟨1, Steps.one h⟩
  | trans p q ihp ihq =>
    rcases ihp with ⟨m,hm⟩
    rcases ihq with ⟨n,hn⟩
    exact ⟨m+n, Steps.append hm hn⟩

theorem p3Path_iff_positive_steps {X : Type} (T : Tolerance X) (x y : X) :
    QuotientAtlas.Tolerance.Path T x y ↔ ∃ n, 0 < n ∧ Steps T.r n x y := by
  constructor
  · intro hp
    rcases p3Path_has_steps hp with ⟨n,hn⟩
    exact ⟨n+1, Nat.succ_pos n, Steps.next hn (T.refl y)⟩
  · rintro ⟨n,_,hn⟩; exact hn.toP3Path

/-- Imported QAT-T13 exactification with the new positive-length notation. -/
theorem SPT_T1_exactification_iff_positive_steps {X : Type} (T : Tolerance X) (x y : X) :
    (QuotientAtlas.Tolerance.ExactRepair T).r x y ↔
      ∃ n, 0 < n ∧ Steps T.r n x y :=
  (QuotientAtlas.Tolerance.exactRepair_iff_path T x y).trans
    (p3Path_iff_positive_steps T x y)

end SurrogatePackaging
