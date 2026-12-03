import Std

/-!
Kernel-checked finite witnesses for the life mathematics review.
These prove the represented counterexamples and counts; they do not formalize
the simulators, KL's analytic properties, or the empirical experiment.
-/
namespace LifeReview

def SymmetricFlow {α : Type} (flow : α → α → Nat) : Prop :=
  ∀ a b, flow a b = flow b a

def clockFlow (a b : Fin 3) : Nat :=
  if b.val = (a.val + 1) % 3 then 1 else 0

def rowTotal (flow : Fin 3 → Fin 3 → Nat) (a : Fin 3) : Nat :=
  ((List.finRange 3).map (flow a)).foldl (· + ·) 0

def columnTotal (flow : Fin 3 → Fin 3 → Nat) (b : Fin 3) : Nat :=
  ((List.finRange 3).map (fun a => flow a b)).foldl (· + ·) 0

-- Normalizing these flows by 3 gives the stationary ordered-pair law.
theorem clock_has_uniform_marginals :
    ∀ a, rowTotal clockFlow a = 1 ∧ columnTotal clockFlow a = 1 := by decide

theorem clock_not_reversible : ¬ SymmetricFlow clockFlow := by
  intro h
  have h01 := h ⟨0, by decide⟩ ⟨1, by decide⟩
  change 1 = 0 at h01
  exact Nat.noConfusion h01

-- The detailed-balance premise must apply to the phase channel as well.
theorem weighted_mixture_symmetric {α : Type} (F G : α → α → Nat)
    (hF : SymmetricFlow F) (hG : SymmetricFlow G) (a b : Nat) :
    SymmetricFlow (fun i j => a * F i j + b * G i j) := by
  intro i j
  change a * F i j + b * G i j = a * F j i + b * G j i
  rw [hF i j, hG i j]

def alternating (i : Fin 8) : Bool := i.val % 2 == 0
def chunked (i : Fin 8) : Bool := i.val < 4

def shift (labels : Fin 8 → Bool) (s i : Fin 8) : Bool :=
  labels ⟨(i.val + s.val) % 8, Nat.mod_lt _ (by decide)⟩

def matchCount (predictions labels : Fin 8 → Bool) : Nat :=
  ((List.finRange 8).filter (fun i => predictions i == labels i)).length

-- Full cyclic group: identity and schedule-equivalent shifts are included.
def shiftTailCount (predictions labels : Fin 8 → Bool) : Nat :=
  ((List.finRange 8).filter (fun s =>
    matchCount predictions (shift labels s) >= matchCount predictions labels)).length

theorem alternating_perfect_accuracy : matchCount alternating alternating = 8 := by decide
theorem chunked_perfect_accuracy : matchCount chunked chunked = 8 := by decide
theorem alternating_full_shift_tail : shiftTailCount alternating alternating = 4 := by decide
theorem chunked_full_shift_tail : shiftTailCount chunked chunked = 1 := by decide

-- At alpha = 1/10, rejection requires tail count * 10 <= group size.
theorem alternating_cannot_pass_point_one :
    ¬ shiftTailCount alternating alternating * 10 ≤ 8 := by decide
theorem chunked_cannot_pass_point_one :
    ¬ shiftTailCount chunked chunked * 10 ≤ 8 := by decide

def signTailCount : Nat :=
  ((List.range 16).filter (fun mask =>
    ((List.range 4).map (fun i => if mask / 2^i % 2 == 0 then 1 else 0)).foldl (· + ·) 0 >= 4)).length

-- Four positive paired contributions: only the all-positive assignment ties.
theorem four_pair_full_sign_tail : signTailCount = 1 := by decide

-- A four-state rectangle: selective work on the token edges is not a
-- globally conservative gradient, even though each increment uses ΔPhi.
def rectanglePhi (i : Fin 4) : Int := if i.val % 2 == 0 then 0 else 2
def rectangleDelta (i : Fin 4) : Int :=
  rectanglePhi ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ - rectanglePhi i
def selectiveWork (i : Fin 4) : Int :=
  if i.val % 2 == 0 then -rectangleDelta i else 0

theorem closed_potential_deltas_telescope :
    ((List.finRange 4).map rectangleDelta).foldl (· + ·) 0 = 0 := by decide
theorem selective_work_not_conservative :
    ((List.finRange 4).map selectiveWork).foldl (· + ·) 0 = -4 := by decide

-- Audit the transitive logical dependencies of the exported witnesses.
#print axioms clock_has_uniform_marginals
#print axioms clock_not_reversible
#print axioms weighted_mixture_symmetric
#print axioms alternating_full_shift_tail
#print axioms chunked_full_shift_tail
#print axioms four_pair_full_sign_tail
#print axioms closed_potential_deltas_telescope
#print axioms selective_work_not_conservative

end LifeReview
