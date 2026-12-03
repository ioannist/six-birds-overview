import C3.Generated.Phase1AggregateDefs
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem C3_T1_generated_decoder_binding : recoveryCode=recoverySource := by
  simp only [recoveryCode,recoverySource,fieldRows,List.map_append,block00_recovery,block01_recovery,block02_recovery,block03_recovery,block04_recovery,block05_recovery,block06_recovery,block07_recovery,block08_recovery,block09_recovery,block10_recovery,block11_recovery,block12_recovery,block13_recovery,block14_recovery,block15_recovery,block16_recovery,block17_recovery,block18_recovery,block19_recovery,block20_recovery,block21_recovery,block22_recovery,block23_recovery,block24_recovery,block25_recovery,block26_recovery,block27_recovery,block28_recovery,block29_recovery]

theorem C3_T1_generated_recovery_code_decodes :
    recoveryCode.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by
  simp only [recoveryCode,List.all_append,block00_recovery_decodes,block01_recovery_decodes,block02_recovery_decodes,block03_recovery_decodes,block04_recovery_decodes,block05_recovery_decodes,block06_recovery_decodes,block07_recovery_decodes,block08_recovery_decodes,block09_recovery_decodes,block10_recovery_decodes,block11_recovery_decodes,block12_recovery_decodes,block13_recovery_decodes,block14_recovery_decodes,block15_recovery_decodes,block16_recovery_decodes,block17_recovery_decodes,block18_recovery_decodes,block19_recovery_decodes,block20_recovery_decodes,block21_recovery_decodes,block22_recovery_decodes,block23_recovery_decodes,block24_recovery_decodes,block25_recovery_decodes,block26_recovery_decodes,block27_recovery_decodes,block28_recovery_decodes,block29_recovery_decodes,Bool.and_self]

theorem C3_T1_generated_recovery_source_decodes :
    recoverySource.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by
  rw [← C3_T1_generated_decoder_binding]
  exact C3_T1_generated_recovery_code_decodes

theorem C3_T1_generated_recovery_consistent : C3.Boundary.Table.Consistent recoverySource := by
  intro a ha b hb he
  have hall:=List.all_eq_true.mp C3_T1_generated_recovery_source_decodes
  have hda : decodeRecoveryKey a.1=a.2 := by simpa only [decide_eq_true_eq] using hall a ha
  have hdb : decodeRecoveryKey b.1=b.2 := by simpa only [decide_eq_true_eq] using hall b hb
  exact hda.symm.trans ((congrArg decodeRecoveryKey he).trans hdb)

theorem C3_T1_generated_decoder_valid :
    C3.Boundary.Table.Valid recoverySource (.decoder recoveryCode) := by
  rw [C3_T1_generated_decoder_binding]
  exact ⟨fun r hr=>C3.Boundary.Table.lookup_reached recoverySource
    C3_T1_generated_recovery_consistent r hr,fun r hr=>⟨r,hr,rfl⟩⟩

theorem C3_T1_generated_decoder_checked :
    C3.Boundary.Table.check recoverySource (.decoder recoveryCode)=true :=
  (C3.Boundary.Table.C3_T1_checker _ _).mpr C3_T1_generated_decoder_valid

end C3.Generated.Phase1Data
