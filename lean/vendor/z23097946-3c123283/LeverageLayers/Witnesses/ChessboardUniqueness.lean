import LeverageLayers.Witnesses.Chessboard
namespace LeverageLayers.Chessboard
open Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem endpoint_bounds : ∀ e : Placement,
    1 ≤ (endpoints e).1 ∧ (endpoints e).1 < 63 ∧
    1 ≤ (endpoints e).2 ∧ (endpoints e).2 < 63 := by decide +kernel

def firstSquare (e : Placement) : RemainingSquare :=
  ⟨(endpoints e).1 - 1, by have := endpoint_bounds e; omega⟩
def secondSquare (e : Placement) : RemainingSquare :=
  ⟨(endpoints e).2 - 1, by have := endpoint_bounds e; omega⟩

theorem incidence_column : ∀ e : Placement,
    (fun s => incidence s e) = Pi.single (firstSquare e) 1 + Pi.single (secondSquare e) 1 := by
  decide +kernel

theorem placement_constraint (c : RemainingSquare → ℚ)
    (hc : incidence.transpose.mulVec c = 0) (e : Placement) :
    c (firstSquare e) + c (secondSquare e) = 0 := by
  have h := congrFun hc e
  change (fun s => incidence s e) ⬝ᵥ c = 0 at h
  rw [incidence_column, add_dotProduct, single_dotProduct, single_dotProduct] at h
  simpa using h

def treeDepth (s : RemainingSquare) : ℕ :=
  remainingNumber s / 8 + if remainingNumber s % 8 = 0 then 1 else remainingNumber s % 8 - 1

def parentNumber (s : RemainingSquare) : ℕ :=
  if remainingNumber s % 8 = 0 then remainingNumber s + 1
  else if 1 < remainingNumber s % 8 then remainingNumber s - 1
  else if s = 0 then 1 else remainingNumber s - 8

private theorem parent_bounds : ∀ s : RemainingSquare,
    1 ≤ parentNumber s ∧ parentNumber s < 63 := by decide +kernel

def parentSquare (s : RemainingSquare) : RemainingSquare :=
  ⟨parentNumber s - 1, by have := parent_bounds s; omega⟩

def parentPlacementNumber (s : RemainingSquare) : ℕ :=
  if remainingNumber s % 8 = 0 then (remainingNumber s / 8) * 7 - 1
  else if 1 < remainingNumber s % 8 then (remainingNumber s / 8) * 7 + remainingNumber s % 8 - 2
  else remainingNumber s + 45

private theorem parentPlacement_bound : ∀ s : RemainingSquare,
    parentPlacementNumber s < 108 := by decide +kernel

def parentPlacement (s : RemainingSquare) : Placement :=
  ⟨parentPlacementNumber s, parentPlacement_bound s⟩

/-- These legal edges form a rooted spanning tree with strictly decreasing depth. -/
theorem parent_decreases : ∀ s : RemainingSquare, s ≠ 0 →
    treeDepth (parentSquare s) < treeDepth s := by decide +kernel

theorem parent_endpoints : ∀ s : RemainingSquare, s ≠ 0 →
    (firstSquare (parentPlacement s) = s ∧ secondSquare (parentPlacement s) = parentSquare s) ∨
    (secondSquare (parentPlacement s) = s ∧ firstSquare (parentPlacement s) = parentSquare s) := by
  decide +kernel

theorem colouring_parent : ∀ s : RemainingSquare, s ≠ 0 → χ s + χ (parentSquare s) = 0 := by
  decide +kernel

theorem colouring_root : χ 0 = -1 := by norm_num [χ, remainingNumber]

theorem kernel_unique (c : RemainingSquare → ℚ) (hc : incidence.transpose.mulVec c = 0) :
    c = (-c 0) • χ := by
  have he (s : RemainingSquare) (hs : s ≠ 0) : c s + c (parentSquare s) = 0 := by
    have h := placement_constraint c hc (parentPlacement s)
    rcases parent_endpoints s hs with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · simpa [ha,hb] using h
    · simpa [ha,hb, add_comm] using h
  have hall : ∀ n, ∀ s, treeDepth s = n → c s = -c 0 * χ s := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn
      by_cases hs : s = 0
      · subst s; rw [colouring_root]; ring
      · have hp := ih (treeDepth (parentSquare s)) (hn ▸ parent_decreases s hs) (parentSquare s) rfl
        have h1 := he s hs
        have h2 := colouring_parent s hs
        have h2' : χ (parentSquare s) = -χ s := by linarith
        calc
          c s = -c (parentSquare s) := by linarith
          _ = -(-c 0 * χ (parentSquare s)) := congrArg Neg.neg hp
          _ = -c 0 * χ s := by rw [h2']; ring
  ext s
  exact hall (treeDepth s) s rfl

/-- The algebraic nullspace of the 108×62 transpose has dimension exactly one over ℚ. -/
theorem kernel_finrank : Module.finrank ℚ (LinearMap.ker incidence.transpose.mulVecLin) = 1 := by
  let v : LinearMap.ker incidence.transpose.mulVecLin := ⟨χ, colouring_annihilates⟩
  apply finrank_eq_one v
  · intro h
    have hz := congrArg (fun z : LinearMap.ker incidence.transpose.mulVecLin => z.val 0) h
    change χ 0 = 0 at hz
    rw [colouring_root] at hz
    norm_num at hz
  · intro w
    refine ⟨-w.val 0, ?_⟩
    apply Subtype.ext
    exact (kernel_unique w.val w.property).symm
end LeverageLayers.Chessboard
