import C2.Closure.Kernel

/-! Same native boundary, source law and selected input at each induction step.
The audit state is not supplied to the local controller. -/
namespace C2.Closure
open C1 C1.Execution C1.FiniteLaw
noncomputable section

inductive SupportedWord (c : C2.Config) (rho : ResponseLaw) : C2.State → List C2.Input → Prop where
 | nil (s) : SupportedWord c rho s []
 | cons (s : C2.State) (i : C2.Input) (is : List C2.Input)
     (move : i.move ∈ (C2.Control.actualSystem c rho).moves s.live)
     (reply : ∃ w, (i.answers,w) ∈ (rho i.move s.live).atoms ∧ 0 < w)
     (tail : SupportedWord c rho (C2.advance c s i).1 is) :
     SupportedWord c rho s (i::is)

theorem C2_T6_native_word_safe (c : C2.Config) (rho : ResponseLaw)
    {s : C2.State} {is : List C2.Input} (h : SupportedWord c rho s is)
    (hs : C2.Control.kernel (C2.Control.actualSystem c rho) s.live = true) :
    C2.Control.kernel (C2.Control.actualSystem c rho) (C2.run c s is).1.live = true := by
  revert hs
  induction h with
  | nil s => intro hs; exact hs
  | cons s i is hm ha ht ih =>
    intro hs
    have step := C2.Control.C2_T3_retained_response_safe c rho s i.move i.answers hs hm ha
    simpa only [C2.run] using ih step

theorem C2_T6_native_row_equation (c : C2.Config) (rho : ResponseLaw)
    (s : Carrier c rho) (m : Admitted c rho s) (full : C2.State)
    (h : full.live = s.val) (f : C2.Live → Rat) :
    expect (row c rho s m) (fun u => f u.val) =
    expect (C1.FiniteLaw.map (rho m.val s.val)
      (fun a => (C2.advance c full ⟨m.val,a⟩).1.live)) f := by
  rw [C2_T6_no_renormalization]
  have hh := C2.C2_T1_actual_micro_law c full m.val (rho m.val s.val) f
  rw [h] at hh
  exact hh.symm

/-- No certificate is borrowed from a different run: safety and accounts refer
to the identical Config, start, actual input list and returned native result. -/
theorem C2_T6_same_execution (c : C2.Config) (rho : ResponseLaw)
    (s : C2.State) (is : List C2.Input) (h : SupportedWord c rho s is)
    (hs : C2.Control.kernel (C2.Control.actualSystem c rho) s.live = true) :
    C2.Control.kernel (C2.Control.actualSystem c rho) (C2.run c s is).1.live = true ∧
    C2.Resources.stock (C2.run c s is).1.live + C2.Resources.spentSum (C2.run c s is).2 =
      C2.Resources.stock s.live + C2.Resources.supplySum (C2.run c s is).2 :=
  ⟨C2_T6_native_word_safe c rho h hs, C2.Resources.C2_T4_telescope c s is⟩

theorem C2_T6_represented_clock_same_step (offset : A → Rat) (actor : A)
    (c : C2.Config) (s : C2.State) (i : C2.Input) :
    C2.Clocks.calibratedAdvance offset actor c s i = some (C2.advance c s i) :=
  C2.Clocks.C2_T2_actual_source_epoch offset actor c s i

theorem C2_T6_bounded_quiet_segment (c : C2.Config) {s u : C2.Live}
    {ms : List C2.Move} (h : C2.Scheduling.Unfinished c s ms u) : ms.length < 14 :=
  C2.Scheduling.C2_T2_no_fourteen_unfinished c h

end
end C2.Closure
