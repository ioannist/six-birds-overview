import C2.Phase4

/-! C2-T6: an induced controlled law on the COMPUTED safe subtype. The input
is an actual Config and conditional source law. No field says globallyClosed.
The optional finite-region implementation is justified by C2_T3_closed_region_exact.
The generated restricted table is checked in `StoredCertificate`. -/
namespace C2.Closure
open C1 C1.Execution C1.FiniteLaw
noncomputable section

abbrev ResponseLaw := C2.Move → C2.Live → Law (Key → Option Nat)
abbrev Carrier (c : C2.Config) (rho : ResponseLaw) :=
  {s : C2.Live // C2.Control.kernel (C2.Control.actualSystem c rho) s = true}
abbrev Admitted (c : C2.Config) (rho : ResponseLaw) (s : Carrier c rho) :=
  {m : C2.Move // m ∈ (C2.Control.actualSystem c rho).moves s.val}

theorem C2_T6_support_closed (c : C2.Config) (rho : ResponseLaw)
    (s : Carrier c rho) (m : Admitted c rho s) :
    Every (C2.microLaw c s.val m.val (rho m.val s.val))
      (fun u => C2.Control.kernel (C2.Control.actualSystem c rho) u = true) := by
  intro u w hu hw
  have hsupport : u ∈ C2.Control.support
      (C2.microLaw c s.val m.val (rho m.val s.val)) :=
    (C2.Control.mem_support _ _).mpr ⟨w, hu, hw⟩
  have fixed := (C2.Control.C2_T3_kernel_fixed (C2.Control.actualSystem c rho) s.val).mp s.property
  exact (fixed.2.2 m.val m.property).2 u hsupport

def row (c : C2.Config) (rho : ResponseLaw) (s : Carrier c rho)
    (m : Admitted c rho s) : Law (Carrier c rho) :=
  C2.Control.restrictLaw (C2.microLaw c s.val m.val (rho m.val s.val))
    (C2.Control.kernel (C2.Control.actualSystem c rho)) (C2_T6_support_closed c rho s m)

theorem C2_T6_row_normalized (c : C2.Config) (rho : ResponseLaw)
    (s : Carrier c rho) (m : Admitted c rho s) :
    expect (row c rho s m) (fun _ => 1) = 1 := (row c rho s m).normalized

theorem C2_T6_no_renormalization (c : C2.Config) (rho : ResponseLaw)
    (s : Carrier c rho) (m : Admitted c rho s) (f : C2.Live → Rat) :
    expect (row c rho s m) (fun u => f u.val) =
      expect (C2.microLaw c s.val m.val (rho m.val s.val)) f :=
  C2.Control.C2_T3_restriction_no_conditioning _ _ _ f

theorem C2_T6_member_safe (c : C2.Config) (rho : ResponseLaw) (s : Carrier c rho) :
    (C2.Control.actualSystem c rho).safe s.val = true :=
  C2.Control.C2_T3_kernel_safe _ s.val s.property

theorem C2_T6_menu_inhabited (c : C2.Config) (rho : ResponseLaw) (s : Carrier c rho) :
    Nonempty (Admitted c rho s) := by
  have h := (C2.Control.C2_T3_kernel_fixed (C2.Control.actualSystem c rho) s.val).mp s.property
  cases he : (C2.Control.actualSystem c rho).moves s.val with
  | nil => exact False.elim (h.2.1 he)
  | cons m ms => exact ⟨⟨m, by simp [he]⟩⟩

abbrev ControlledInput (c : C2.Config) (rho : ResponseLaw) :=
  (s : Carrier c rho) × Admitted c rho s

def kernel (c : C2.Config) (rho : ResponseLaw) :
    LadderCompose.StochasticKernel (ControlledInput c rho) (Carrier c rho) := by
  classical
  exact C1.FiniteLaw.kernel (fun z => row c rho z.1 z.2)

theorem C2_T6_controlled_kernel_normalized (c : C2.Config) (rho : ResponseLaw)
    (z : ControlledInput c rho) : LadderCompose.rowMass (kernel c rho z) = 1 :=
  (kernel c rho).row_mass_one z

/-- Full four-ticket actual commissioning. Inhabitance is derived from the
previously constructed startup and invariant, not supplied as a closure flag. -/
def commissionedFour (p : C2.Policy) (ps : Fin 4) (seed : Fin 2) (ticket : Fin 4) :
    Carrier (C2.Control.Laboratory.canonical p) C2.Control.Laboratory.rho :=
  ⟨(C2.«initialize» (C2.Control.Laboratory.canonical p) 0 ps (some seed) 0
      (fun k _ => C2.Control.Laboratory.answers ticket k)).final.live,
    C2.Control.Laboratory.C2_T3_all_initialized_support p ps seed ticket⟩

def initializedLaw (p : C2.Policy) (mu : Law (Fin 4 × Fin 2 × Fin 4)) :
    Law (Carrier (C2.Control.Laboratory.canonical p) C2.Control.Laboratory.rho) :=
  C1.FiniteLaw.map mu (fun z => commissionedFour p z.1 z.2.1 z.2.2)

theorem C2_T6_initialized_mass (p : C2.Policy) (mu : Law (Fin 4 × Fin 2 × Fin 4)) :
    expect (initializedLaw p mu) (fun _ => 1) = 1 := (initializedLaw p mu).normalized

theorem C2_T6_actual_inhabitant (p : C2.Policy) :
    Nonempty (Carrier (C2.Control.Laboratory.canonical p) C2.Control.Laboratory.rho) :=
  ⟨commissionedFour p 0 0 0⟩

end
end C2.Closure
