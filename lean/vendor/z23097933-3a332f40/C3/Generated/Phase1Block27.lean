import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states27 : List C2.Live := [
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none }]
def fields27 : List (List Nat) := [
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 3, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]]
def nativeCodes27 : List Nat := [24294109976040, 24294109976928, 24294109977816, 24294109982811, 24294316416171, 24294522848643, 24296793607056, 24296793607944, 24296793608832, 24296793609720, 24296793610608, 24296793611496, 24296793612384, 24297000039528, 24297000040416, 24297000041304, 24297000042192, 24297000043080, 24297000043968, 24297000044856, 24297206483211, 24297412915683, 24914855088672, 24914855089560, 24914855090448, 24914855091336, 24914855092224, 24914855093112, 24915061521144, 24915061522032, 24915061522920, 24915061523808]
def actionRows27 : List Row := [
  ⟨864, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨865, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨866, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨867, .serve, 1, [⟨868, 1⟩]⟩,
  ⟨868, .serve, 1, [⟨329, 1⟩]⟩,
  ⟨868, .wait, 1, [⟨869, 1⟩]⟩,
  ⟨869, .serve, 1, [⟨328, 1⟩]⟩,
  ⟨870, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨870, .wait, 1, [⟨877, 1⟩]⟩,
  ⟨871, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨871, .wait, 1, [⟨878, 1⟩]⟩,
  ⟨872, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨872, .wait, 1, [⟨879, 1⟩]⟩,
  ⟨873, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨873, .wait, 1, [⟨880, 1⟩]⟩,
  ⟨874, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨874, .wait, 1, [⟨881, 1⟩]⟩,
  ⟨875, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨875, .wait, 1, [⟨882, 1⟩]⟩,
  ⟨876, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨876, .wait, 1, [⟨883, 1⟩]⟩,
  ⟨877, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨878, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨879, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨880, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨881, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨882, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨883, .serve, 1, [⟨884, 1⟩]⟩,
  ⟨884, .serve, 1, [⟨365, 1⟩]⟩,
  ⟨884, .wait, 1, [⟨885, 1⟩]⟩,
  ⟨885, .serve, 1, [⟨364, 1⟩]⟩,
  ⟨886, .serve, 1, [⟨929, 1⟩]⟩,
  ⟨886, .wait, 1, [⟨892, 1⟩]⟩,
  ⟨887, .serve, 1, [⟨930, 1⟩]⟩,
  ⟨887, .wait, 1, [⟨893, 1⟩]⟩,
  ⟨888, .serve, 1, [⟨931, 1⟩]⟩,
  ⟨888, .wait, 1, [⟨894, 1⟩]⟩,
  ⟨889, .serve, 1, [⟨932, 1⟩]⟩,
  ⟨889, .wait, 1, [⟨895, 1⟩]⟩,
  ⟨890, .serve, 1, [⟨933, 1⟩]⟩,
  ⟨890, .wait, 1, [⟨896, 1⟩]⟩,
  ⟨891, .serve, 1, [⟨934, 1⟩]⟩,
  ⟨891, .wait, 1, [⟨897, 1⟩]⟩,
  ⟨892, .serve, 1, [⟨928, 1⟩]⟩,
  ⟨893, .serve, 1, [⟨929, 1⟩]⟩,
  ⟨894, .serve, 1, [⟨930, 1⟩]⟩,
  ⟨895, .serve, 1, [⟨931, 1⟩]⟩]
def actionKeyCodes27 : List Nat := [1728, 1730, 1732, 1734, 1736, 1737, 1738, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1769, 1770, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1786, 1788, 1790]
def recoveryCode27 : List C3.Boundary.Table.Row := [
  ([7, 0, 2, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [7, 3, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 0, 9, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 3, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0])]
theorem block27_length : states27.length=32 := by decide
theorem block27_fields : states27.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields27 := by decide
theorem block27_codes : fields27.map mixedCode=nativeCodes27 := by decide
theorem block27_state_codes :
    states27.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes27 := by decide
theorem block27_native_codes_chain : nativeCodes27.IsChain (fun a b=>a<b) := by decide
theorem block27_faults : states27.all (fun s=>decide (s.fault=none))=true := by decide
theorem block27_bounds : states27.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block27_actions_length : actionRows27.length=47 := by decide
theorem block27_actions_ok : actionRows27.all (rowOK 944)=true := by decide
theorem block27_actions_expected :
    actionRows27.map (fun r=>(r.state,r.move))=expectedKeysAt 864 states27 := by decide
theorem block27_action_codes :
    actionRows27.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes27 := by decide
theorem block27_action_codes_chain : actionKeyCodes27.IsChain (fun a b=>a<b) := by decide
theorem block27_recovery : fields27.map recoveryRow=recoveryCode27 := by decide
theorem block27_recovery_decodes :
    recoveryCode27.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
