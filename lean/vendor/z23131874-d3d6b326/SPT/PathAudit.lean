import SPT.FiniteKL
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Rev

namespace SPT

universe u v
variable {A : Type u} {B : Type v}

/-- A coordinatewise observation commutes with reversal when its actual maps
    do. The proof reindexes the finite sum, rather than postulating a macro law. -/
theorem finitePush_reverse [Fintype A] [DecidableEq B]
    (f : A → B) (rA : A → A) (rB : B → B)
    (hA : Function.Involutive rA) (hB : Function.Involutive rB)
    (hcomm : ∀ a, f (rA a) = rB (f a)) (p : A → ℝ) (b : B) :
    finitePush f (p ∘ rA) b = finitePush f p (rB b) := by
  classical
  simp only [finitePush, Finset.sum_filter, Function.comp_apply]
  let e : A ≃ A := ⟨rA, rA, hA, hA⟩
  calc
    (∑ i, if f i = b then p (rA i) else 0) =
        ∑ i, if f (rA i) = b then p (rA (rA i)) else 0 :=
      (e.sum_comp (fun i => if f i = b then p (rA i) else 0)).symm
    _ = ∑ i, if f i = rB b then p i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hiff : rB (f i) = b ↔ f i = rB b := by
        constructor
        · intro h
          simpa only [hB (f i)] using congrArg rB h
        · intro h
          rw [h, hB]
      simp only [hcomm, hA i, hiff]

/-- Reversal on a length-n finite path. n=T+1 in the Markov application. -/
def pathReverse {Z : Type*} (n : ℕ) (w : Fin n → Z) : Fin n → Z :=
  fun i => w i.rev

theorem pathReverse_involutive {Z : Type*} (n : ℕ) :
    Function.Involutive (pathReverse (Z := Z) n) := by
  intro w
  funext i
  simp [pathReverse]

/-- Observe the actual path at every time, without fitting a macro kernel. -/
def pathLens {Z X : Type*} (f : Z → X) (n : ℕ) (w : Fin n → Z) : Fin n → X :=
  fun i => f (w i)

theorem pathLens_reverse {Z X : Type*} (f : Z → X) (n : ℕ) (w : Fin n → Z) :
    pathLens f n (pathReverse n w) = pathReverse n (pathLens f n w) := rfl

theorem pathPush_reverse {Z X : Type*} [Fintype Z] [DecidableEq X]
    (f : Z → X) (n : ℕ) (p : (Fin n → Z) → ℝ) :
    finitePush (pathLens f n) (p ∘ pathReverse n) =
      (finitePush (pathLens f n) p) ∘ pathReverse n := by
  funext w
  exact finitePush_reverse (pathLens f n) (pathReverse n) (pathReverse n)
    (pathReverse_involutive n) (pathReverse_involutive n) (pathLens_reverse f n) p w

/-- Path-space arrow for any finite nonnegative law, Markov or otherwise. -/
noncomputable def finitePathArrow {Z : Type*} [Fintype Z] (n : ℕ)
    (p : (Fin n → Z) → ℝ) : ENNReal := finiteKL p (p ∘ pathReverse n)

/-- Data processing for the TRUE coarse path law, including singular support.
    No Markov assumption on the coarse law and no positivity threshold occur. -/
theorem finitePathArrow_data_processing {Z X : Type*}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (f : Z → X) (n : ℕ) (p : (Fin n → Z) → ℝ) (hp : ∀ w, 0 ≤ p w) :
    finitePathArrow n (finitePush (pathLens f n) p) ≤ finitePathArrow n p := by
  unfold finitePathArrow
  rw [← pathPush_reverse f n p]
  exact finiteKL_data_processing _ _ _ hp (fun w => hp (pathReverse n w))

theorem finitePathArrow_eq_zero_iff {Z : Type*} [Fintype Z]
    (n : ℕ) (p : (Fin n → Z) → ℝ) (hp : ∀ w, 0 ≤ p w) :
    finitePathArrow n p = 0 ↔ ∀ w, p w = p (pathReverse n w) := by
  rw [finitePathArrow, finiteKL_eq_zero_iff p (p ∘ pathReverse n) hp
    (fun w => hp (pathReverse n w))]
  exact funext_iff

/-- Reverse paths form a bijection, so their total mass equals the forward mass.
    With supported reversal, the arrow is the usual KL logarithmic sum. -/
theorem finitePathArrow_eq_log_sum {Z : Type*} [Fintype Z]
    (n : ℕ) (p : (Fin n → Z) → ℝ) (hs : SupportedBy p (p ∘ pathReverse n)) :
    finitePathArrow n p =
      ENNReal.ofReal (∑ w, p w * Real.log (p w / p (pathReverse n w))) := by
  let e : (Fin n → Z) ≃ (Fin n → Z) :=
    ⟨pathReverse n, pathReverse n, pathReverse_involutive n, pathReverse_involutive n⟩
  exact finiteKL_eq_log_sum p (p ∘ pathReverse n) hs (e.sum_comp p).symm

/-- The actual coordinatewise bijection on paths. -/
def pathEquiv {Z X : Type*} (c : Z ≃ X) (n : ℕ) :
    (Fin n → Z) ≃ (Fin n → X) :=
  ⟨pathLens c n, pathLens c.symm n,
    by intro w; funext i; exact c.symm_apply_apply (w i),
    by intro w; funext i; exact c.apply_symm_apply (w i)⟩

/-- A lossless coordinate reencoding preserves the actual path arrow exactly.
    This closes the audit part of the bijective finite-state compilation bridge. -/
theorem finitePathArrow_reencoding {Z X : Type*}
    [Fintype Z] [Fintype X] [DecidableEq X]
    (c : Z ≃ X) (n : ℕ) (p : (Fin n → Z) → ℝ) :
    finitePathArrow n (finitePush (pathLens c n) p) = finitePathArrow n p := by
  let cp := pathEquiv c n
  have hpush (r : (Fin n → Z) → ℝ) : finitePush (pathLens c n) r = r ∘ cp.symm := by
    funext w
    exact finitePush_equiv cp r w
  unfold finitePathArrow
  rw [← pathPush_reverse c n p, hpush, hpush]
  exact finiteKL_reencoding cp p (p ∘ pathReverse n)

/-- At horizon zero there is only one time coordinate, so reversal is identity. -/
theorem zero_horizon_pathArrow {Z : Type*} [Fintype Z]
    (p : (Fin 1 → Z) → ℝ) (hp : ∀ w, 0 ≤ p w) : finitePathArrow 1 p = 0 := by
  apply (finitePathArrow_eq_zero_iff 1 p hp).mpr
  intro w
  congr 1
  funext i
  congr 1
  exact Subsingleton.elim _ _

/-- A constant observation can erase every arrow, including an infinite one.
    This is the actual pushed-forward law, with no fitted macro process. -/
theorem constant_lens_pathArrow_zero {Z : Type*} [Fintype Z]
    (n : ℕ) (p : (Fin n → Z) → ℝ) (hp : ∀ w, 0 ≤ p w) :
    finitePathArrow n (finitePush (pathLens (fun _ : Z => ()) n) p) = 0 := by
  apply (finitePathArrow_eq_zero_iff _ _ (finitePush_nonneg _ hp)).mpr
  intro w
  congr 1

end SPT
