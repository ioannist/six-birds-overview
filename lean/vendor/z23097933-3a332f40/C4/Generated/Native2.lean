import C4.Generated.Native2Coverage0
import C4.Generated.Native2Coverage1
import C4.Generated.Native2Coverage2
import C4.Generated.Native2Coverage3
import C4.Generated.Native2Coverage4
import C4.Generated.Native2Coverage5
import C4.Generated.Native2Coverage6
import C4.Generated.Native2Coverage7
import C4.Generated.Native2Coverage8
import C4.Generated.Native2Coverage9
namespace C4.Generated.Native2

theorem C4_T3_complete_native_coverage : Covers := by
  unfold Covers
  intro i m t h
  by_cases h0 : i.val < 106
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk0 i ⟨by omega, h0⟩ m t h
    exact ⟨r, C4_T3_coverageRows0_mem hr, hs, hm, ht⟩
  by_cases h1 : i.val < 212
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk1 i ⟨by omega, h1⟩ m t h
    exact ⟨r, C4_T3_coverageRows1_mem hr, hs, hm, ht⟩
  by_cases h2 : i.val < 318
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk2 i ⟨by omega, h2⟩ m t h
    exact ⟨r, C4_T3_coverageRows2_mem hr, hs, hm, ht⟩
  by_cases h3 : i.val < 425
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk3 i ⟨by omega, h3⟩ m t h
    exact ⟨r, C4_T3_coverageRows3_mem hr, hs, hm, ht⟩
  by_cases h4 : i.val < 532
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk4 i ⟨by omega, h4⟩ m t h
    exact ⟨r, C4_T3_coverageRows4_mem hr, hs, hm, ht⟩
  by_cases h5 : i.val < 629
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk5 i ⟨by omega, h5⟩ m t h
    exact ⟨r, C4_T3_coverageRows5_mem hr, hs, hm, ht⟩
  by_cases h6 : i.val < 735
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk6 i ⟨by omega, h6⟩ m t h
    exact ⟨r, C4_T3_coverageRows6_mem hr, hs, hm, ht⟩
  by_cases h7 : i.val < 842
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk7 i ⟨by omega, h7⟩ m t h
    exact ⟨r, C4_T3_coverageRows7_mem hr, hs, hm, ht⟩
  by_cases h8 : i.val < 928
  · obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk8 i ⟨by omega, h8⟩ m t h
    exact ⟨r, C4_T3_coverageRows8_mem hr, hs, hm, ht⟩
  obtain ⟨r, hr, hs, hm, ht⟩ := C4_T3_coverage_chunk9 i ⟨by omega, i.isLt⟩ m t h
  exact ⟨r, C4_T3_coverageRows9_mem hr, hs, hm, ht⟩

theorem C4_T3_drain_rank_max : ∀ i : Fin 944,drainRank (state i)≤12 := by
  intro i
  by_cases h0 : i.val < 106
  · exact C4_T3_drain_chunk0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 212
  · exact C4_T3_drain_chunk1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 318
  · exact C4_T3_drain_chunk2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 425
  · exact C4_T3_drain_chunk3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 532
  · exact C4_T3_drain_chunk4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 629
  · exact C4_T3_drain_chunk5 i ⟨by omega, h5⟩
  by_cases h6 : i.val < 735
  · exact C4_T3_drain_chunk6 i ⟨by omega, h6⟩
  by_cases h7 : i.val < 842
  · exact C4_T3_drain_chunk7 i ⟨by omega, h7⟩
  by_cases h8 : i.val < 928
  · exact C4_T3_drain_chunk8 i ⟨by omega, h8⟩
  exact C4_T3_drain_chunk9 i ⟨by omega, i.isLt⟩

end C4.Generated.Native2
