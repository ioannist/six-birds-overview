import GeneratorCurrency.Core
import C2.Clocks.Examples
import C2.Resources.Transfers

namespace GeneratorCurrency.Witnesses

/-- W-D3-0: a three-cycle on a finite carrier. -/
def sigma : _root_.Equiv (Fin 3) (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

def validity : ValiditySet (Fin 3) := {e | e = _root_.Equiv.refl _ ∨ e = sigma}

/-- W-D3-0: the declared set contains the identity and the cycle. -/
theorem W_D3_0_members : (_root_.Equiv.refl (Fin 3)) ∈ validity ∧ sigma ∈ validity := by
  constructor
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- W-D3-0: the inverse of the cycle is not declared valid. -/
theorem W_D3_0_inverse : sigma.symm ∉ validity := by
  intro h
  rcases h with h | h
  · have h0 := congrArg (fun e : _root_.Equiv (Fin 3) (Fin 3) => e 0) h
    simp [sigma] at h0
  · have h0 := congrArg (fun e : _root_.Equiv (Fin 3) (Fin 3) => e 0) h
    simp [sigma] at h0

/-- W-D3-0: composing the cycle with itself leaves the validity set. -/
theorem W_D3_0_composition : sigma.trans sigma ∉ validity := by
  intro h
  rcases h with h | h
  · have h0 := congrArg (fun e : _root_.Equiv (Fin 3) (Fin 3) => e 0) h
    simp [sigma] at h0
  · have h0 := congrArg (fun e : _root_.Equiv (Fin 3) (Fin 3) => e 0) h
    simp [sigma] at h0

/-- W-D3-0: the directed cycle is a declared binary relation. -/
def directedCycle : FiniteRelational (Fin 3) where
  Index := Unit
  arity := fun _ => 2
  rel := fun _ xs => xs 1 = sigma (xs 0)

def cycleAut : AuditedSymmetry directedCycle where
  equiv := sigma
  forward := by
    intro i xs h
    cases i
    let z : Fin (directedCycle.arity PUnit.unit) := (0 : Fin 2)
    let o : Fin (directedCycle.arity PUnit.unit) := (1 : Fin 2)
    change sigma (xs o) = sigma (sigma (xs z))
    simpa [z, o, directedCycle] using congrArg sigma h
  inverse := by
    intro i xs h
    cases i
    let z : Fin (directedCycle.arity PUnit.unit) := (0 : Fin 2)
    let o : Fin (directedCycle.arity PUnit.unit) := (1 : Fin 2)
    change sigma.symm (xs o) = sigma (sigma.symm (xs z))
    rw [h]
    simp [z, o, directedCycle]

private def auditedId {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) : AuditedSymmetry P where
  equiv := _root_.Equiv.refl X
  forward := by intro i xs h; simpa using h
  inverse := by intro i xs h; simpa using h

private def auditedInv {X : Type*} [Fintype X] [DecidableEq X]
    {P : FiniteRelational X} (g : AuditedSymmetry P) : AuditedSymmetry P where
  equiv := g.equiv.symm
  forward := g.inverse
  inverse := g.forward

private def auditedComp {X : Type*} [Fintype X] [DecidableEq X]
    {P : FiniteRelational X} (g h : AuditedSymmetry P) : AuditedSymmetry P where
  equiv := h.equiv.trans g.equiv
  forward := by
    intro i xs hr
    have hh := h.forward i xs hr
    have hg := g.forward i (h.equiv ∘ xs) hh
    simpa [Function.comp_def] using hg
  inverse := by
    intro i xs hr
    have hg := g.inverse i xs hr
    have hh := h.inverse i (g.equiv.symm ∘ xs) hg
    simpa [Function.comp_def] using hh

/-- W-D3-0: structural audited symmetries contain identity and close under
inverse and composition, unlike the arbitrary validity set above. -/
theorem W_D3_0_structural_closure :
    (auditedId directedCycle).equiv = _root_.Equiv.refl _ ∧
    (auditedInv cycleAut).equiv = sigma.symm ∧
    (auditedComp cycleAut cycleAut).equiv = sigma.trans sigma := by
  exact ⟨rfl, rfl, rfl⟩

/-- D3-T0.2: first stage is identity, every later stage swaps. -/
def swapProtocol : StageProtocol Bool where
  step t := if t = 0 then id else Bool.not

theorem T0_2_first : swapProtocol.cumulative 1 = id := by
  funext x
  simp [StageProtocol.cumulative, swapProtocol]

theorem T0_2_second : swapProtocol.cumulative 2 = Bool.not := by
  funext x
  simp [StageProtocol.cumulative, swapProtocol]

/-- D3-T0.2: the cumulative maps violate the time-action law. -/
theorem T0_2_swap_protocol :
    swapProtocol.cumulative (1 + 1) ≠
      swapProtocol.cumulative 1 ∘ swapProtocol.cumulative 1 := by
  intro h
  have h0 := congrArg (fun f : Bool → Bool => f false) h
  simp [T0_2_first, T0_2_second] at h0

/-- W-D3-1: a genuine nontrivial action by a five-cycle. -/
def fiveCycle : TemporalAction ℕ (ZMod 5) where
  run t x := x + (t : ZMod 5)
  zero := by funext x; simp
  add := by
    intro s t
    funext x
    simp [Function.comp_def, add_assoc, add_comm, add_left_comm]

theorem W_D3_1_nontrivial : fiveCycle.run 1 ≠ id := by
  intro h
  have h0 := congrArg (fun f : ZMod 5 → ZMod 5 => f 0) h
  have h1 : (1 : ZMod 5) = 0 := by simpa [fiveCycle] using h0
  exact (by decide : (1 : ZMod 5) ≠ 0) h1

/-- W-D3-1: every conserved rational charge on the transitive cycle is constant. -/
theorem W_D3_1_constant (Q : Charge (ZMod 5)) (h : Conserved fiveCycle Q) :
    ∀ x y, Q x = Q y := by
  intro x y
  let d : ZMod 5 := y - x
  have hd : (d.val : ZMod 5) = d := ZMod.natCast_zmod_val d
  have hy : fiveCycle.run d.val x = y := by
    simp [fiveCycle, hd, d]
  rw [← hy, h d.val x]

/-- W-D3-2: two two-cycles carry distinct conserved rational labels. -/
def labelCharge : Charge (Fin 4) := fun x => if x.val < 2 then 1 else 5 / 2

def labelLedger : TransitionLedger (Fin 4) where
  Edge := Fin 4
  source := id
  target := ![1, 0, 3, 2]
  transfer := fun _ => 0

def noPorts : PortPackage labelCharge where
  ports := []

theorem W_D3_2_conserved : ∀ e, labelCharge (labelLedger.target e) =
    labelCharge (labelLedger.source e) := by
  intro e
  fin_cases e <;> rfl

theorem W_D3_2_distinct : labelCharge 0 = 1 ∧ labelCharge 2 = 5 / 2 ∧
    labelCharge 0 ≠ labelCharge 2 := by
  norm_num [labelCharge]

theorem W_D3_2_no_transfer : ¬ noPorts.Transferable ∧
    ∀ x a y, ¬ noPorts.Licensed x a y := by
  constructor
  · rintro ⟨x, a, y, h⟩
    exact (by simpa [PortPackage.Licensed, noPorts] using h.2)
  · intro x a y
    simp [PortPackage.Licensed, noPorts]

/-- W-D3-2 positive control: only the deposit `0 --3/2→ 2` is enabled. -/
def labelDepositPort : TransferPort labelCharge where
  apply x a := if x = 0 ∧ a = (3 / 2 : ℚ) then some 2 else none
  charge_change := by
    intro x a x' h
    split_ifs at h with hc
    · rcases hc with ⟨rfl, rfl⟩
      cases h
      norm_num [labelCharge]

def positivePortPackage : PortPackage labelCharge where
  ports := [labelDepositPort]

/-- W-D3-2: the enabled nonzero deposit is licensed and makes this package
transferable, while the same charge is conserved by every internal edge. -/
theorem W_D3_2_positive_control :
    labelDepositPort.apply 0 (3 / 2) = some 2 ∧
    labelCharge 2 = labelCharge 0 + (3 / 2 : ℚ) ∧
    positivePortPackage.Licensed 0 (3 / 2) 2 ∧
    positivePortPackage.Transferable := by
  have enabled : labelDepositPort.apply 0 (3 / 2) = some 2 := by
    norm_num [labelDepositPort]
  have charge : labelCharge 2 = labelCharge 0 + (3 / 2 : ℚ) := by
    norm_num [labelCharge]
  have licensed : positivePortPackage.Licensed 0 (3 / 2) 2 := by
    refine ⟨by norm_num, labelDepositPort, ?_, enabled⟩
    simp [positivePortPackage]
  exact ⟨enabled, charge, licensed, ⟨0, 3 / 2, 2, licensed⟩⟩

/-- W-D3-3: unit transfers around a directed triangle. -/
def triangleLedger : TransitionLedger (Fin 3) where
  Edge := Fin 3
  source := ![0, 1, 2]
  target := ![1, 2, 0]
  transfer := fun _ => 1

/-- W-D3-3: each posting is +1 to the system and -1 to the exterior. -/
theorem W_D3_3_balanced (e : Fin 3) :
    triangleLedger.transfer e + (-triangleLedger.transfer e) = 0 := by
  simp [triangleLedger]

/-- W-D3-3: the loop sum is three. -/
theorem W_D3_3_loop_sum :
    (∑ e : Fin 3, triangleLedger.transfer e) = 3 := by
  simp [Fin.sum_univ_succ, triangleLedger]

/-- W-D3-3: no state potential can integrate the system-side transfers. -/
theorem W_D3_3_nonexact : ¬ triangleLedger.Exact := by
  rintro ⟨φ, hφ⟩
  have h0 := hφ (show triangleLedger.Edge from (0 : Fin 3))
  have h1 := hφ (show triangleLedger.Edge from (1 : Fin 3))
  have h2 := hφ (show triangleLedger.Edge from (2 : Fin 3))
  dsimp [triangleLedger] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

/-- K1: the compiled C2 triangle is another closed-walk obstruction. -/
theorem W_D3_3_C2_triangle :
    ¬ ∃ p, C2.Clocks.Equations (C2.Clocks.Examples.triangle (-4)) p :=
  C2.Clocks.Examples.C2_T2_triangle_obstructed

/-- W-D3-3/K1: the unit ledger encoded in C2's weighted-edge type. -/
def unitC2Triangle : List (C2.Clocks.Edge (Fin 3)) :=
  [⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩]

def unitC2Walk : C2.Clocks.Walk unitC2Triangle 0 0 :=
  .cons (.forward ⟨0, 1, 1⟩ (by simp [unitC2Triangle]))
    (.cons (.forward ⟨1, 2, 1⟩ (by simp [unitC2Triangle]))
      (.cons (.forward ⟨2, 0, 1⟩ (by simp [unitC2Triangle])) (.nil 0)))

theorem W_D3_3_C2_loop_weight : unitC2Walk.weight = 3 := by
  norm_num [unitC2Walk, C2.Clocks.Walk.weight, C2.Clocks.Step.weight]

def unitC2Obstruction : C2.Clocks.Obstruction unitC2Triangle where
  base := 0
  walk := unitC2Walk
  nonzero := by rw [W_D3_3_C2_loop_weight]; norm_num

/-- W-D3-3/K1: the imported generic obstruction excludes every potential
for the same unit-weight graph. -/
theorem W_D3_3_C2_obstruction (p : Fin 3 → ℚ) :
    ¬ C2.Clocks.Equations unitC2Triangle p :=
  C2.Clocks.C2_T2_obstruction_excludes unitC2Obstruction p

/-- W-D3-3/K1: a D3 state potential would solve the corresponding C2
clock equations, so the C2 obstruction applies to this exact witness. -/
theorem W_D3_3_potential_to_C2 (p : Fin 3 → ℚ)
    (hp : triangleLedger.IsPotential p) :
    C2.Clocks.Equations unitC2Triangle p := by
  intro e he
  simp [unitC2Triangle] at he
  rcases he with h | h | h <;> subst e
  · have h₀ := hp (show triangleLedger.Edge from (0 : Fin 3))
    dsimp [triangleLedger] at h₀
    linarith
  · have h₁ := hp (show triangleLedger.Edge from (1 : Fin 3))
    dsimp [triangleLedger] at h₁
    linarith
  · have h₂ := hp (show triangleLedger.Edge from (2 : Fin 3))
    dsimp [triangleLedger] at h₂
    linarith

theorem W_D3_3_nonexact_via_C2 : ¬ triangleLedger.Exact := by
  rintro ⟨p, hp⟩
  exact W_D3_3_C2_obstruction p (W_D3_3_potential_to_C2 p hp)

/-- K3: C2's incidence accounting proves a concrete balanced transfer. -/
theorem W_D3_3_C2_posting :
    (∑ a, C2.Resources.incidence
      ⟨C2.Resources.Account.controller, C2.Resources.Account.plant, 1, 0⟩ a) = 0 :=
  C2.Resources.C2_T4_internal_cancel _

end GeneratorCurrency.Witnesses
