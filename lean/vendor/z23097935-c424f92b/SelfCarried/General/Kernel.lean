import SelfCarried.General.Carriage
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T4.2(a): one admissible empty-contract transition. -/
def Operational.EmptyStep (O : Operational C R) (s u : State C) : Prop :=
  ∃ F, O.Admissible s F ∧ O.step s F ∅ = u

/-- D1-T4.2(a): an explicit finite admissible path, with its length. -/
inductive Operational.EmptyPath (O : Operational C R) : Nat → State C → State C → Prop where
  | refl (s : State C) : EmptyPath O 0 s s
  | cons {n s u v} : O.EmptyStep s u → EmptyPath O n u v → EmptyPath O (n+1) s v

theorem Operational.EmptyPath.append_step (O : Operational C R)
    {n : Nat} {s u v : State C} (h : O.EmptyPath n s u)
    (hstep : O.EmptyStep u v) : O.EmptyPath (n+1) s v := by
  induction h with
  | refl _ => exact .cons hstep (.refl _)
  | @cons n s u w hfirst hrest ih =>
      exact .cons hfirst (ih hstep)

/-- Reachability from initialization by finitely many admissible moves. -/
def Operational.ReachableEmpty (O : Operational C R)
    (B : Finset C) (s : State C) : Prop :=
  ∃ n, O.EmptyPath n (O.init B) s

/-- Every state visited by an empty-contract run is reachable. -/
theorem Run.reachable_empty {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (t : Nat) :
    O.ReachableEmpty B (ρ.states t) := by
  induction t with
  | zero =>
      refine ⟨0, ?_⟩
      rw [ρ.initial]
      exact .refl _
  | succ t ih =>
      obtain ⟨n, hpath⟩ := ih
      refine ⟨n+1, Operational.EmptyPath.append_step O hpath ?_⟩
      refine ⟨ρ.fires t, ρ.admissible t, ?_⟩
      simpa [Contract.empty] using (ρ.successor t).symm

/-- The existential kernel is bounded. -/
theorem Operational.kernel_bounded (O : Operational C R) (T : Finset C)
    {s : State C} (hs : s ∈ O.ExistentialKernel T) : O.Bounded s := by
  obtain ⟨V, hsV, hbounded, _, _⟩ := hs
  exact hbounded s hsV

/-- The existential kernel is safe. -/
theorem Operational.kernel_safe (O : Operational C R) (T : Finset C)
    {s : State C} (hs : s ∈ O.ExistentialKernel T) :
    T ⊆ O.present s := by
  obtain ⟨V, hsV, _, hsafe, _⟩ := hs
  exact hsafe s hsV

/-- The existential kernel is closed under some admissible move at
each of its states. -/
theorem Operational.kernel_has_successor (O : Operational C R) (T : Finset C)
    {s : State C} (hs : s ∈ O.ExistentialKernel T) :
    ∃ F, O.Admissible s F ∧ O.step s F ∅ ∈ O.ExistentialKernel T := by
  obtain ⟨V, hsV, hbounded, hsafe, hstep⟩ := hs
  obtain ⟨F, hF, hnext⟩ := hstep s hsV
  exact ⟨F, hF, ⟨V, hnext, hbounded, hsafe, hstep⟩⟩

/-- A run's safe tail is a bounded, safe, successor-closed witness set. -/
theorem Run.safe_tail_in_kernel {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (T : Finset C) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t)) :
    ρ.states t₀ ∈ O.ExistentialKernel T := by
  let V : Set (State C) := {s | ∃ t, t₀ ≤ t ∧ ρ.states t = s}
  refine ⟨V, ⟨t₀, le_refl _, rfl⟩, ?_, ?_, ?_⟩
  · rintro s ⟨t, ht, rfl⟩
    exact ρ.bounded t
  · rintro s ⟨t, ht, rfl⟩
    exact hsafe t ht
  · rintro s ⟨t, ht, rfl⟩
    refine ⟨ρ.fires t, ρ.admissible t, t+1, by omega, ?_⟩
    simpa [Contract.empty] using (ρ.successor t)

/-- Any self-carried target has a reachable bounded state in the
existential kernel. -/
theorem Operational.selfCarried_reaches_kernel (O : Operational C R)
    (B T : Finset C) (h : O.SelfCarried B T) :
    ∃ s, O.ReachableEmpty B s ∧ O.Bounded s ∧
      s ∈ O.ExistentialKernel T := by
  obtain ⟨ρ, t₀, hsafe⟩ := h
  exact ⟨ρ.states t₀, ρ.reachable_empty t₀, ρ.bounded t₀,
    ρ.safe_tail_in_kernel T t₀ hsafe⟩

/-- A state can reach the kernel along a finite admissible path. -/
def Operational.CanReachKernel (O : Operational C R) (T : Finset C)
    (s : State C) : Prop :=
  ∃ n, ∃ u, O.EmptyPath n s u ∧ u ∈ O.ExistentialKernel T

/-- The least number of steps from a state to the kernel. -/
noncomputable def Operational.kernelDistance (O : Operational C R)
    (T : Finset C) (s : State C) (h : O.CanReachKernel T s) : Nat :=
  by classical exact Nat.find h

theorem Operational.kernelDistance_spec (O : Operational C R)
    (T : Finset C) (s : State C) (h : O.CanReachKernel T s) :
    ∃ u, O.EmptyPath (O.kernelDistance T s h) s u ∧
      u ∈ O.ExistentialKernel T := by
  classical
  exact Nat.find_spec h

/-- Outside the kernel, a shortest path offers an admissible move
that strictly reduces the remaining path length. -/
theorem Operational.kernel_progress (O : Operational C R) (T : Finset C)
    (s : State C) (h : O.CanReachKernel T s)
    (hout : s ∉ O.ExistentialKernel T) :
    ∃ F, O.Admissible s F ∧
      ∃ hnext : O.CanReachKernel T (O.step s F ∅),
        O.kernelDistance T (O.step s F ∅) hnext < O.kernelDistance T s h := by
  classical
  obtain ⟨u, hpath, hu⟩ := O.kernelDistance_spec T s h
  cases hdist : O.kernelDistance T s h with
  | zero =>
      rw [hdist] at hpath
      cases hpath
      exact False.elim (hout hu)
  | succ n =>
      rw [hdist] at hpath
      cases hpath with
      | cons hstep hrest =>
          obtain ⟨F, hF, hs⟩ := hstep
          subst hs
          have hn : O.CanReachKernel T (O.step s F ∅) :=
            ⟨n, u, hrest, hu⟩
          refine ⟨F, hF, hn, ?_⟩
          have hle : O.kernelDistance T (O.step s F ∅) hn ≤ n :=
            Nat.find_le (p := fun k => ∃ v, O.EmptyPath k (O.step s F ∅) v ∧
              v ∈ O.ExistentialKernel T) ⟨u, hrest, hu⟩
          omega

/-- A positional strategy follows shortest paths to the kernel and then
uses the kernel's local sustaining moves. -/
noncomputable def Operational.kernelPolicy (O : Operational C R)
    (T : Finset C) : PositionalPolicy O := by
  classical
  refine { choose := ?_, admissible := ?_ }
  · intro s
    exact if hk : s ∈ O.ExistentialKernel T then
      Classical.choose (O.kernel_has_successor T hk)
    else if hr : O.CanReachKernel T s then
      Classical.choose (O.kernel_progress T s hr hk)
    else ∅
  · intro s
    dsimp
    split_ifs with hk hr
    · exact (Classical.choose_spec (O.kernel_has_successor T hk)).1
    · exact (Classical.choose_spec (O.kernel_progress T s hr hk)).1
    · constructor
      · exact Finset.empty_subset _
      · intro k _
        simp

/-- One transition chosen by the positional kernel policy. -/
noncomputable def Operational.kernelNext (O : Operational C R)
    (T : Finset C) (s : State C) : State C :=
  O.step s ((O.kernelPolicy T).choose s) ∅

theorem Operational.kernelPolicy_stays (O : Operational C R)
    (T : Finset C) {s : State C} (hs : s ∈ O.ExistentialKernel T) :
    O.kernelNext T s ∈ O.ExistentialKernel T := by
  have hspec := (Classical.choose_spec (O.kernel_has_successor T hs)).2
  simpa [Operational.kernelNext, Operational.kernelPolicy, hs] using hspec

theorem Operational.kernelPolicy_progress (O : Operational C R)
    (T : Finset C) (s : State C)
    (hr : O.CanReachKernel T s) (hk : s ∉ O.ExistentialKernel T) :
    ∃ hnext : O.CanReachKernel T (O.kernelNext T s),
      O.kernelDistance T (O.kernelNext T s) hnext < O.kernelDistance T s hr := by
  have hspec := (Classical.choose_spec (O.kernel_progress T s hr hk)).2
  simpa [Operational.kernelNext, Operational.kernelPolicy, hk, hr] using hspec

/-- From any state with a finite path to the kernel, one positional
policy reaches the kernel after finitely many rounds. -/
theorem Operational.kernelPolicy_enters (O : Operational C R)
    (T : Finset C) (s : State C) (hs : O.CanReachKernel T s) :
    ∃ n, ((O.kernelNext T)^[n]) s ∈ O.ExistentialKernel T := by
  classical
  have go : ∀ m, ∀ s (hs : O.CanReachKernel T s),
      O.kernelDistance T s hs = m →
      ∃ n, ((O.kernelNext T)^[n]) s ∈ O.ExistentialKernel T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro s hs hm
        by_cases hk : s ∈ O.ExistentialKernel T
        · exact ⟨0, by simpa using hk⟩
        obtain ⟨hn, hlt⟩ := O.kernelPolicy_progress T s hs hk
        obtain ⟨n, hgoal⟩ := ih _ (by omega) (O.kernelNext T s) hn rfl
        refine ⟨n+1, ?_⟩
        simpa only [Function.iterate_succ_apply] using hgoal
  exact go (O.kernelDistance T s hs) s hs rfl

theorem Operational.kernelTrajectory_eq_iterate (O : Operational C R)
    (B T : Finset C) (n : Nat) :
    O.trajectory B (Contract.empty O) (O.kernelPolicy T) n =
      ((O.kernelNext T)^[n]) (O.init B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Operational.trajectory, Operational.kernelNext,
        Function.iterate_succ_apply']
      rw [ih]
      rfl

/-- D1-T4.2(a): a reachable kernel state yields a positional
self-carriage certificate. -/
theorem Operational.reachable_kernel_positional (O : Operational C R)
    (B T : Finset C)
    (h : ∃ s, O.ReachableEmpty B s ∧ O.Bounded s ∧
      s ∈ O.ExistentialKernel T) :
    ∃ π : PositionalPolicy O, ∃ t₀,
      ∀ t, t₀ ≤ t → T ⊆ O.present (O.trajectory B (Contract.empty O) π t) := by
  obtain ⟨s, ⟨n, hpath⟩, _, hkernel⟩ := h
  have hreach : O.CanReachKernel T (O.init B) :=
    ⟨n, s, hpath, hkernel⟩
  obtain ⟨t₀, hiter⟩ := O.kernelPolicy_enters T (O.init B) hreach
  let π := O.kernelPolicy T
  have hstart : O.trajectory B (Contract.empty O) π t₀ ∈
      O.ExistentialKernel T := by
    rw [O.kernelTrajectory_eq_iterate]
    exact hiter
  have hstep : ∀ u ∈ O.ExistentialKernel T,
      O.step u (π.choose u) ∅ ∈ O.ExistentialKernel T := by
    intro u hu
    exact O.kernelPolicy_stays T hu
  have hsafe : ∀ u ∈ O.ExistentialKernel T, T ⊆ O.present u := by
    intro u hu
    exact O.kernel_safe T hu
  have hcarry := O.positive_certificate B T π t₀
    (O.ExistentialKernel T) hstart hstep hsafe
  obtain ⟨ρ, _, hρ⟩ := hcarry
  -- The positive certificate uses exactly the run generated by `π`.
  exact ⟨π, t₀, by intro t ht; exact hsafe _ (by
    have hstay : ∀ n, O.trajectory B (Contract.empty O) π (t₀+n) ∈
        O.ExistentialKernel T := by
      intro n
      induction n with
      | zero => simpa using hstart
      | succ n ih =>
          simpa [Nat.add_succ, Operational.trajectory] using hstep _ ih
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hstay n)⟩

/-- D1-T4.2(a): self-carriage is equivalent to reaching a bounded state
in the existential kernel; the reverse direction has a positional witness. -/
theorem Operational.selfCarried_iff_reachable_kernel (O : Operational C R)
    (B T : Finset C) :
    O.SelfCarried B T ↔
      ∃ s, O.ReachableEmpty B s ∧ O.Bounded s ∧
        s ∈ O.ExistentialKernel T := by
  constructor
  · exact O.selfCarried_reaches_kernel B T
  · intro h
    obtain ⟨π, t₀, hsafe⟩ := O.reachable_kernel_positional B T h
    exact ⟨O.runOfPolicy B (Contract.empty O) π, t₀, hsafe⟩

end SelfCarried
