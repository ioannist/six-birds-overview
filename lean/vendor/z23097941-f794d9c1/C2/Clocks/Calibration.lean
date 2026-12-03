import C2.Clocks.Solver
import C2.Runtime

/-! Same-rate coordinate maps. The source epoch is an explicitly retained
native discrete coordinate. No physical synchronization or drift calibration is
inferred from a potential. Numerical units and release-time conversion matter. -/
namespace C2.Clocks

def display {A : Type} (offset : A → ℚ) (actor : A) (epoch : Nat) : ℚ :=
  (epoch : ℚ)+offset actor

def corrected {A : Type} (offset : A → ℚ) (actor : A) (stamp : ℚ) : ℚ :=
  stamp-offset actor

theorem C2_T2_correct_display {A : Type} (offset : A → ℚ) (actor : A) (epoch : Nat) :
    corrected offset actor (display offset actor epoch)=(epoch:ℚ) := by
  simp [corrected,display]

def decodeNat (r : ℚ) : Option Nat :=
  if r.den=1 ∧ 0≤r.num then some r.num.toNat else none

theorem decodeNat_cast (n : Nat) : decodeNat (n:ℚ)=some n := by
  simp [decodeNat]

theorem C2_T2_epoch_roundtrip {A : Type} (offset : A → ℚ) (actor : A) (epoch : Nat) :
    decodeNat (corrected offset actor (display offset actor epoch))=some epoch := by
  rw [C2_T2_correct_display,decodeNat_cast]

def calibratedAdvance {A : Type} (offset : A → ℚ) (actor : A)
    (c : C2.Config) (s : C2.State) (i : C2.Input) : Option (C2.State × Option C2.Event) :=
  match decodeNat (corrected offset actor (display offset actor s.tick)) with
  | none=>none
  | some t=>some (C2.advance c {s with tick:=t} i)

theorem C2_T2_actual_source_epoch {A : Type} (offset : A → ℚ) (actor : A)
    (c : C2.Config) (s : C2.State) (i : C2.Input) :
    calibratedAdvance offset actor c s i=some (C2.advance c s i) := by
  simp [calibratedAdvance,C2_T2_epoch_roundtrip]

def transit {A : Type} (offset : A → ℚ) (sender receiver : A) (sent received : ℚ) : ℚ :=
  corrected offset receiver received-corrected offset sender sent

theorem C2_T2_actual_delay {A : Type} (offset : A → ℚ) (sender receiver : A)
    (s r : Nat) :
    transit offset sender receiver (display offset sender s) (display offset receiver r)
      =(r:ℚ)-(s:ℚ) := by simp [transit,C2_T2_correct_display]

def fitsDelay (delta low high : ℚ) : Bool := decide (low≤delta ∧ delta≤high)

theorem C2_T2_delay_check (delta low high : ℚ) :
    fitsDelay delta low high=true ↔ low≤delta ∧ delta≤high := by simp [fitsDelay]

theorem C2_T2_gauge_preserves_delay {A : Type} (offset : A → ℚ)
    (sender receiver : A) (s r k : ℚ) :
    transit (fun a=>offset a+k) sender receiver (s+k) (r+k)=transit offset sender receiver s r := by
  simp [transit,corrected]

theorem C2_T2_offsets_not_delay : fitsDelay (3:ℚ) 1 2=false := by decide

theorem C2_T2_raw_display_can_break_release :
    ¬ ((11:ℚ)≥12) ∧ display (fun _ : Unit=>(100:ℚ)) () 11≥12 := by
  norm_num [display]

end C2.Clocks
