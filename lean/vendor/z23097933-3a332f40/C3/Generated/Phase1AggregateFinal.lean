import C3.Generated.Phase1AggregateBindings
import C3.Generated.Phase1AggregateActions
import C3.Generated.Phase1AggregateRecovery
import C3.Generated.Phase1AggregateCounts
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

 theorem C3_T1_generated_data_valid : dataOK nativeStates fieldRows actionRows initialRow=true := by
   have hrows : actionRows.all (rowOK nativeStates.length)=true := by
     rw [C3_T1_generated_state_count]
     exact C3_T1_generated_actions_ok
   have hinitial : initialOK nativeStates.length initialRow=true := by
     rw [C3_T1_generated_state_count]
     decide
   simp only [dataOK, Bool.and_eq_true, decide_eq_true_eq]
   exact ⟨⟨⟨⟨⟨⟨C3_T1_generated_native_binding,C3_T1_generated_native_nodup⟩,
     C3_T1_generated_faults⟩,hrows⟩,hinitial⟩,C3_T1_generated_action_keys_nodup⟩,
     C3_T1_generated_menu_exact⟩
 theorem C3_T1_generated_field_bounds_checked :
    nativeStates.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by
  simp only [nativeStates,List.all_append,block00_bounds,block01_bounds,block02_bounds,block03_bounds,block04_bounds,block05_bounds,block06_bounds,block07_bounds,block08_bounds,block09_bounds,block10_bounds,block11_bounds,block12_bounds,block13_bounds,block14_bounds,block15_bounds,block16_bounds,block17_bounds,block18_bounds,block19_bounds,block20_bounds,block21_bounds,block22_bounds,block23_bounds,block24_bounds,block25_bounds,block26_bounds,block27_bounds,block28_bounds,block29_bounds,Bool.and_self]
 theorem C3_T1_generated_field_bounds :
    ∀s∈nativeStates,C3.Boundary.Views.InBounds (C3.Input.C2.fields s) := by
   simpa only [List.all_eq_true,decide_eq_true_eq] using C3_T1_generated_field_bounds_checked

/-- Every actual selected constituent readout is retained by the rich view.
The source is exactly this literal list, not an unexplored global product. -/
abbrev State := {s:C2.Live // s∈nativeStates}
 theorem C3_T1_generated_recovery (r:C2.Live→List Nat) :
    C3.Boundary.Recovers (fun s:State=>C3.Input.C2.whole s.val) (fun s=>r s.val) := by
  apply (C3.Boundary.C3_T1_recovery_iff _ _).mpr
  intro s t h
  have hsf : s.val.fault=none := by
    have hall:=List.all_eq_true.mp C3_T1_generated_faults
    simpa only [decide_eq_true_eq] using hall s.val s.property
  have htf : t.val.fault=none := by
    have hall:=List.all_eq_true.mp C3_T1_generated_faults
    simpa only [decide_eq_true_eq] using hall t.val t.property
  have he := C3.Boundary.Views.C3_T1_view_injective h
  exact congrArg r (C3.Input.C2.C3_T1_native_field_injective s.val t.val hsf htf he)
end C3.Generated.Phase1Data
