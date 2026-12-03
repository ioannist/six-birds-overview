import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states26 : List C2.Live := [
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none }]
def fields26 : List (List Nat) := [
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]]
def nativeCodes26 : List Nat := [24290600611584, 24290600612472, 24290807040504, 24290807041392, 24290807042280, 24290807043168, 24290807044056, 24290807044944, 24293490675072, 24293490675960, 24293490676848, 24293490677736, 24293490678624, 24293490679512, 24293697107544, 24293697108432, 24293697109320, 24293697110208, 24293697111096, 24293697111984, 24293903540016, 24293903540904, 24293903541792, 24293903542680, 24293903543568, 24293903544456, 24293903545344, 24293903550339, 24294109972488, 24294109973376, 24294109974264, 24294109975152]
def actionRows26 : List Row := [
  ⟨832, .serve, 1, [⟨875, 1⟩]⟩,
  ⟨832, .wait, 1, [⟨838, 1⟩]⟩,
  ⟨833, .serve, 1, [⟨876, 1⟩]⟩,
  ⟨833, .wait, 1, [⟨839, 1⟩]⟩,
  ⟨834, .serve, 1, [⟨870, 1⟩]⟩,
  ⟨835, .serve, 1, [⟨871, 1⟩]⟩,
  ⟨836, .serve, 1, [⟨872, 1⟩]⟩,
  ⟨837, .serve, 1, [⟨873, 1⟩]⟩,
  ⟨838, .serve, 1, [⟨874, 1⟩]⟩,
  ⟨839, .serve, 1, [⟨875, 1⟩]⟩,
  ⟨840, .serve, 1, [⟨853, 1⟩]⟩,
  ⟨840, .wait, 1, [⟨846, 1⟩]⟩,
  ⟨841, .serve, 1, [⟨854, 1⟩]⟩,
  ⟨841, .wait, 1, [⟨847, 1⟩]⟩,
  ⟨842, .serve, 1, [⟨855, 1⟩]⟩,
  ⟨842, .wait, 1, [⟨848, 1⟩]⟩,
  ⟨843, .serve, 1, [⟨856, 1⟩]⟩,
  ⟨843, .wait, 1, [⟨849, 1⟩]⟩,
  ⟨844, .serve, 1, [⟨857, 1⟩]⟩,
  ⟨844, .wait, 1, [⟨850, 1⟩]⟩,
  ⟨845, .serve, 1, [⟨858, 1⟩]⟩,
  ⟨845, .wait, 1, [⟨851, 1⟩]⟩,
  ⟨846, .serve, 1, [⟨852, 1⟩]⟩,
  ⟨847, .serve, 1, [⟨853, 1⟩]⟩,
  ⟨848, .serve, 1, [⟨854, 1⟩]⟩,
  ⟨849, .serve, 1, [⟨855, 1⟩]⟩,
  ⟨850, .serve, 1, [⟨856, 1⟩]⟩,
  ⟨851, .serve, 1, [⟨857, 1⟩]⟩,
  ⟨852, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨852, .wait, 1, [⟨860, 1⟩]⟩,
  ⟨853, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨853, .wait, 1, [⟨861, 1⟩]⟩,
  ⟨854, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨854, .wait, 1, [⟨862, 1⟩]⟩,
  ⟨855, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨855, .wait, 1, [⟨863, 1⟩]⟩,
  ⟨856, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨856, .wait, 1, [⟨864, 1⟩]⟩,
  ⟨857, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨857, .wait, 1, [⟨865, 1⟩]⟩,
  ⟨858, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨858, .wait, 1, [⟨866, 1⟩]⟩,
  ⟨859, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨859, .wait, 1, [⟨867, 1⟩]⟩,
  ⟨860, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨861, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨862, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨863, .serve, 1, [⟨868, 1⟩]⟩]
def actionKeyCodes26 : List Nat := [1664, 1665, 1666, 1667, 1668, 1670, 1672, 1674, 1676, 1678, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1705, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1722, 1724, 1726]
def recoveryCode26 : List C3.Boundary.Table.Row := [
  ([7, 0, 1, 2, 2, 0, 6, 0, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 9, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 3, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 9, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 3, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0])]
theorem block26_length : states26.length=32 := by decide
theorem block26_fields : states26.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields26 := by decide
theorem block26_codes : fields26.map mixedCode=nativeCodes26 := by decide
theorem block26_state_codes :
    states26.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes26 := by decide
theorem block26_native_codes_chain : nativeCodes26.IsChain (fun a b=>a<b) := by decide
theorem block26_faults : states26.all (fun s=>decide (s.fault=none))=true := by decide
theorem block26_bounds : states26.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block26_actions_length : actionRows26.length=48 := by decide
theorem block26_actions_ok : actionRows26.all (rowOK 944)=true := by decide
theorem block26_actions_expected :
    actionRows26.map (fun r=>(r.state,r.move))=expectedKeysAt 832 states26 := by decide
theorem block26_action_codes :
    actionRows26.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes26 := by decide
theorem block26_action_codes_chain : actionKeyCodes26.IsChain (fun a b=>a<b) := by decide
theorem block26_recovery : fields26.map recoveryRow=recoveryCode26 := by decide
theorem block26_recovery_decodes :
    recoveryCode26.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
