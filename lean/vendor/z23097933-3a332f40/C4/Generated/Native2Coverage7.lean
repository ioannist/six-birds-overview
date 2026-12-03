import C4.Generated.Native2RowsCore
namespace C4.Generated.Native2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open C2

theorem C4_T3_coverage_chunk7 :
    ∀ i : Fin 944, 735 ≤ i.val ∧ i.val < 842 → ∀ m : Fin 2, ∀ t : Fin 4,
      C2.allowed (C2.schedulerView (state i))
        (if m=0 then Move.serve else Move.wait)=true →
      ∃ r∈coverageRows7,r.source=i ∧ r.move=m ∧ r.ticket=t := by
  decide

theorem C4_T3_drain_chunk7 :
    ∀ i : Fin 944, 735 ≤ i.val ∧ i.val < 842 → drainRank (state i)≤12 := by
  decide

end C4.Generated.Native2
