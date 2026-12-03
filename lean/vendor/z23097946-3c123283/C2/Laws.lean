import C2.Runtime

/-! No new probability foundation: finite conditional experiments use C1's
unchanged list laws and P4's rational kernels. A selected reply fixture is not a
proof of its source distribution. Fault sinks retain their mass. -/
namespace C2
open C1 C1.Execution C1.FiniteLaw
open scoped BigOperators

 def microLaw (c : Config) (s : Live) (m : Move) (replies : Law (Key → Option Nat)) : Law Live :=
   map replies (fun a=>selected c s m a)
 def finiteKernel (c : Config) (m : Move) (rho : Live → Law (Key → Option Nat)) :
    LadderCompose.StochasticKernel Live Live := kernel (fun s=>microLaw c s m (rho s))

 theorem C2_T1_law_normalized (c : Config) (s : Live) (m : Move) (rho : Law (Key → Option Nat)) :
    expect (microLaw c s m rho) (fun _=>1)=1 := (microLaw c s m rho).normalized
 theorem C2_T1_kernel_normalized (c : Config) (m : Move) (rho : Live → Law (Key → Option Nat)) (s : Live) :
    LadderCompose.rowMass (finiteKernel c m rho s)=1 := (finiteKernel c m rho).row_mass_one s

 theorem C2_T1_actual_micro_law (c : Config) (s : State) (m : Move)
    (rho : Law (Key → Option Nat)) (f : Live → Rat) :
    expect (map rho (fun a=>(advance c s ⟨m,a⟩).1.live)) f=expect (microLaw c s.live m rho) f := by
   apply C1_T4_execution_pushforward
   intro a; exact C2_T1_project_step c s ⟨m,a⟩

/-- A law on complete finite selected inputs can include arbitrary correlations.
It is supplied explicitly and is not the product of unspecified marginals. -/
 theorem C2_T1_finite_word_law (c : Config) (mu : Law Ω) (initial : Ω → State)
    (inputs : Ω → List Input) (f : Live → Rat) :
    expect (map mu (fun w=>(run c (initial w) (inputs w)).1.live)) f =
    expect (map mu (fun w=>liveRun c (initial w).live (inputs w))) f := by
   apply C1_T4_execution_pushforward
   intro w; exact C2_T1_finite_refinement c (initial w) (inputs w)

/-- Conditional rows at the reached finite state construct the homogeneous law;
more general prefix-dependent providers use full record laws instead. -/
 def scheduledLaw (c : Config) (rho : Move → Live → Law (Key → Option Nat))
    (mu : Law Live) (word : List Move) : Law Live :=
   evolve (fun m s=>microLaw c s m (rho m s)) mu word
 theorem C2_T1_law_append (c : Config) (rho : Move → Live → Law (Key → Option Nat))
    (mu : Law Live) (xs ys : List Move) :
    scheduledLaw c rho mu (xs++ys)=scheduledLaw c rho (scheduledLaw c rho mu xs) ys :=
   C1_T4_law_word_append _ _ _ _

 def fullExperiment (c : Config) (mu : Law Ω) (start : Ω → State) (inputs : Ω → List Input) :=
   map mu (fun w=>run c (start w) (inputs w))
 theorem C2_T1_fault_mass_retained (c : Config) (mu : Law Ω) (start : Ω → State)
    (inputs : Ω → List Input) : expect (fullExperiment c mu start inputs) (fun _=>1)=1 :=
   (fullExperiment c mu start inputs).normalized

 def seededLaw (c : Config) (mu : Law Ω) (ps : Ω → Fin 4) (provider : Ω → Provider)
    (seed : Option (Fin 2)) (tick : Nat) : Law State :=
   map mu (fun w=>(«initialize» c 0 (ps w) seed tick (provider w)).final)
 theorem C2_T1_initial_joint_law (c : Config) (mu : Law Ω) (ps : Ω → Fin 4)
    (provider : Ω → Provider) (seed : Option (Fin 2)) (t : Nat) :
    expect (seededLaw c mu ps provider seed t) (fun _=>1)=1 := (seededLaw c mu ps provider seed t).normalized

/-- Independent execution judgments are meaningful before any receipt grades. -/
 theorem C2_T1_recorded_law (c : Config) (mu : Law Ω) (initial : Ω → State) (inputs : Ω → List Input)
    (reference : Ω → State × List Event)
    (h:∀ w,Recorded c (initial w) (inputs w) (reference w).1 (reference w).2)
    (test : State × List Event → Rat) :
    expect (fullExperiment c mu initial inputs) test=expect (map mu reference) test := by
   apply C1_T4_execution_pushforward
   intro w; exact (C2_T1_recorded_iff c _ _ _ _).mp (h w)

end C2
