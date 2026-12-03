import C3.Generated.Phase1AggregateDefs
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem C3_T1_generated_native_binding :
    nativeStates.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fieldRows := by
  simp only [nativeStates,fieldRows,List.map_append,block00_fields,block01_fields,block02_fields,block03_fields,block04_fields,block05_fields,block06_fields,block07_fields,block08_fields,block09_fields,block10_fields,block11_fields,block12_fields,block13_fields,block14_fields,block15_fields,block16_fields,block17_fields,block18_fields,block19_fields,block20_fields,block21_fields,block22_fields,block23_fields,block24_fields,block25_fields,block26_fields,block27_fields,block28_fields,block29_fields]

theorem C3_T1_generated_codes_binding :
    fieldRows.map mixedCode=nativeCodes := by
  simp only [fieldRows,nativeCodes,List.map_append,block00_codes,block01_codes,block02_codes,block03_codes,block04_codes,block05_codes,block06_codes,block07_codes,block08_codes,block09_codes,block10_codes,block11_codes,block12_codes,block13_codes,block14_codes,block15_codes,block16_codes,block17_codes,block18_codes,block19_codes,block20_codes,block21_codes,block22_codes,block23_codes,block24_codes,block25_codes,block26_codes,block27_codes,block28_codes,block29_codes]

theorem C3_T1_generated_native_codes_chain : nativeCodes.IsChain (fun a b=>a<b) := by
  exact List.IsChain.append block00_native_codes_chain (List.IsChain.append block01_native_codes_chain (List.IsChain.append block02_native_codes_chain (List.IsChain.append block03_native_codes_chain (List.IsChain.append block04_native_codes_chain (List.IsChain.append block05_native_codes_chain (List.IsChain.append block06_native_codes_chain (List.IsChain.append block07_native_codes_chain (List.IsChain.append block08_native_codes_chain (List.IsChain.append block09_native_codes_chain (List.IsChain.append block10_native_codes_chain (List.IsChain.append block11_native_codes_chain (List.IsChain.append block12_native_codes_chain (List.IsChain.append block13_native_codes_chain (List.IsChain.append block14_native_codes_chain (List.IsChain.append block15_native_codes_chain (List.IsChain.append block16_native_codes_chain (List.IsChain.append block17_native_codes_chain (List.IsChain.append block18_native_codes_chain (List.IsChain.append block19_native_codes_chain (List.IsChain.append block20_native_codes_chain (List.IsChain.append block21_native_codes_chain (List.IsChain.append block22_native_codes_chain (List.IsChain.append block23_native_codes_chain (List.IsChain.append block24_native_codes_chain (List.IsChain.append block25_native_codes_chain (List.IsChain.append block26_native_codes_chain (List.IsChain.append block27_native_codes_chain (List.IsChain.append block28_native_codes_chain (block29_native_codes_chain) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem C3_T1_generated_native_codes_nodup : nativeCodes.Nodup :=
  (List.isChain_iff_pairwise.mp C3_T1_generated_native_codes_chain).imp Nat.ne_of_lt

theorem C3_T1_generated_native_nodup : nativeStates.Nodup := by
  apply nodup_of_map_nodup (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))
  simp only [nativeStates,List.map_append,block00_state_codes,block01_state_codes,block02_state_codes,block03_state_codes,block04_state_codes,block05_state_codes,block06_state_codes,block07_state_codes,block08_state_codes,block09_state_codes,block10_state_codes,block11_state_codes,block12_state_codes,block13_state_codes,block14_state_codes,block15_state_codes,block16_state_codes,block17_state_codes,block18_state_codes,block19_state_codes,block20_state_codes,block21_state_codes,block22_state_codes,block23_state_codes,block24_state_codes,block25_state_codes,block26_state_codes,block27_state_codes,block28_state_codes,block29_state_codes]
  exact C3_T1_generated_native_codes_nodup

theorem C3_T1_generated_faults :
    nativeStates.all (fun s=>decide (s.fault=none))=true := by
  simp only [nativeStates,List.all_append,block00_faults,block01_faults,block02_faults,block03_faults,block04_faults,block05_faults,block06_faults,block07_faults,block08_faults,block09_faults,block10_faults,block11_faults,block12_faults,block13_faults,block14_faults,block15_faults,block16_faults,block17_faults,block18_faults,block19_faults,block20_faults,block21_faults,block22_faults,block23_faults,block24_faults,block25_faults,block26_faults,block27_faults,block28_faults,block29_faults,Bool.and_self]

end C3.Generated.Phase1Data
