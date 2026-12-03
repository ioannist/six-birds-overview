import C3.Generated.Phase1AggregateDefs
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem C3_T1_generated_action_codes_binding :
    (indexKeys actionRows).map actionKeyCode=actionKeyCodes := by
  simp only [indexKeys,actionRows,actionKeyCodes,List.map_append,List.map_map,block00_action_codes,block01_action_codes,block02_action_codes,block03_action_codes,block04_action_codes,block05_action_codes,block06_action_codes,block07_action_codes,block08_action_codes,block09_action_codes,block10_action_codes,block11_action_codes,block12_action_codes,block13_action_codes,block14_action_codes,block15_action_codes,block16_action_codes,block17_action_codes,block18_action_codes,block19_action_codes,block20_action_codes,block21_action_codes,block22_action_codes,block23_action_codes,block24_action_codes,block25_action_codes,block26_action_codes,block27_action_codes,block28_action_codes,block29_action_codes]

theorem C3_T1_generated_action_codes_chain : actionKeyCodes.IsChain (fun a b=>a<b) := by
  exact List.IsChain.append block00_action_codes_chain (List.IsChain.append block01_action_codes_chain (List.IsChain.append block02_action_codes_chain (List.IsChain.append block03_action_codes_chain (List.IsChain.append block04_action_codes_chain (List.IsChain.append block05_action_codes_chain (List.IsChain.append block06_action_codes_chain (List.IsChain.append block07_action_codes_chain (List.IsChain.append block08_action_codes_chain (List.IsChain.append block09_action_codes_chain (List.IsChain.append block10_action_codes_chain (List.IsChain.append block11_action_codes_chain (List.IsChain.append block12_action_codes_chain (List.IsChain.append block13_action_codes_chain (List.IsChain.append block14_action_codes_chain (List.IsChain.append block15_action_codes_chain (List.IsChain.append block16_action_codes_chain (List.IsChain.append block17_action_codes_chain (List.IsChain.append block18_action_codes_chain (List.IsChain.append block19_action_codes_chain (List.IsChain.append block20_action_codes_chain (List.IsChain.append block21_action_codes_chain (List.IsChain.append block22_action_codes_chain (List.IsChain.append block23_action_codes_chain (List.IsChain.append block24_action_codes_chain (List.IsChain.append block25_action_codes_chain (List.IsChain.append block26_action_codes_chain (List.IsChain.append block27_action_codes_chain (List.IsChain.append block28_action_codes_chain (block29_action_codes_chain) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
theorem C3_T1_generated_action_codes_nodup : actionKeyCodes.Nodup :=
  (List.isChain_iff_pairwise.mp C3_T1_generated_action_codes_chain).imp Nat.ne_of_lt

theorem C3_T1_generated_action_keys_nodup : (indexKeys actionRows).Nodup := by
  apply nodup_of_map_nodup actionKeyCode
  rw [C3_T1_generated_action_codes_binding]
  exact C3_T1_generated_action_codes_nodup

theorem C3_T1_generated_actions_expected : indexKeys actionRows=expectedKeys nativeStates := by
  simp only [indexKeys,actionRows,List.map_append,nativeStates,expectedKeys]
  rw [expectedKeysAt_append,block00_length]
  norm_num
  rw [expectedKeysAt_append,block01_length]
  norm_num
  rw [expectedKeysAt_append,block02_length]
  norm_num
  rw [expectedKeysAt_append,block03_length]
  norm_num
  rw [expectedKeysAt_append,block04_length]
  norm_num
  rw [expectedKeysAt_append,block05_length]
  norm_num
  rw [expectedKeysAt_append,block06_length]
  norm_num
  rw [expectedKeysAt_append,block07_length]
  norm_num
  rw [expectedKeysAt_append,block08_length]
  norm_num
  rw [expectedKeysAt_append,block09_length]
  norm_num
  rw [expectedKeysAt_append,block10_length]
  norm_num
  rw [expectedKeysAt_append,block11_length]
  norm_num
  rw [expectedKeysAt_append,block12_length]
  norm_num
  rw [expectedKeysAt_append,block13_length]
  norm_num
  rw [expectedKeysAt_append,block14_length]
  norm_num
  rw [expectedKeysAt_append,block15_length]
  norm_num
  rw [expectedKeysAt_append,block16_length]
  norm_num
  rw [expectedKeysAt_append,block17_length]
  norm_num
  rw [expectedKeysAt_append,block18_length]
  norm_num
  rw [expectedKeysAt_append,block19_length]
  norm_num
  rw [expectedKeysAt_append,block20_length]
  norm_num
  rw [expectedKeysAt_append,block21_length]
  norm_num
  rw [expectedKeysAt_append,block22_length]
  norm_num
  rw [expectedKeysAt_append,block23_length]
  norm_num
  rw [expectedKeysAt_append,block24_length]
  norm_num
  rw [expectedKeysAt_append,block25_length]
  norm_num
  rw [expectedKeysAt_append,block26_length]
  norm_num
  rw [expectedKeysAt_append,block27_length]
  norm_num
  rw [expectedKeysAt_append,block28_length]
  norm_num
  rw [block00_actions_expected,block01_actions_expected,block02_actions_expected,block03_actions_expected,block04_actions_expected,block05_actions_expected,block06_actions_expected,block07_actions_expected,block08_actions_expected,block09_actions_expected,block10_actions_expected,block11_actions_expected,block12_actions_expected,block13_actions_expected,block14_actions_expected,block15_actions_expected,block16_actions_expected,block17_actions_expected,block18_actions_expected,block19_actions_expected,block20_actions_expected,block21_actions_expected,block22_actions_expected,block23_actions_expected,block24_actions_expected,block25_actions_expected,block26_actions_expected,block27_actions_expected,block28_actions_expected,block29_actions_expected]

theorem C3_T1_generated_menu_exact : menuExact nativeStates actionRows=true :=
  menuExact_of_indexKeys_eq_expectedKeys _ _ C3_T1_generated_actions_expected

end C3.Generated.Phase1Data
