import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states28 : List C2.Live := [
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none }]
def fields28 : List (List Nat) := [
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]]
def nativeCodes28 : List Nat := [24915061524696, 24915061525584, 24917745155712, 24917745156600, 24917745157488, 24917745158376, 24917745159264, 24917745160152, 24917951588184, 24917951589072, 24917951589960, 24917951590848, 24917951591736, 24917951592624, 24918158020656, 24918158021544, 24918158022432, 24918158023320, 24918158024208, 24918158025096, 24918158025984, 24918158030979, 24918364453128, 24918364454016, 24918364454904, 24918364455792, 24918364456680, 24918364457568, 24918364458456, 24918364463451, 24918570896811, 24918777329283]
def actionRows28 : List Row := [
  ⟨896, .serve, 1, [⟨932, 1⟩]⟩,
  ⟨897, .serve, 1, [⟨933, 1⟩]⟩,
  ⟨898, .serve, 1, [⟨911, 1⟩]⟩,
  ⟨898, .wait, 1, [⟨904, 1⟩]⟩,
  ⟨899, .serve, 1, [⟨912, 1⟩]⟩,
  ⟨899, .wait, 1, [⟨905, 1⟩]⟩,
  ⟨900, .serve, 1, [⟨913, 1⟩]⟩,
  ⟨900, .wait, 1, [⟨906, 1⟩]⟩,
  ⟨901, .serve, 1, [⟨914, 1⟩]⟩,
  ⟨901, .wait, 1, [⟨907, 1⟩]⟩,
  ⟨902, .serve, 1, [⟨915, 1⟩]⟩,
  ⟨902, .wait, 1, [⟨908, 1⟩]⟩,
  ⟨903, .serve, 1, [⟨916, 1⟩]⟩,
  ⟨903, .wait, 1, [⟨909, 1⟩]⟩,
  ⟨904, .serve, 1, [⟨910, 1⟩]⟩,
  ⟨905, .serve, 1, [⟨911, 1⟩]⟩,
  ⟨906, .serve, 1, [⟨912, 1⟩]⟩,
  ⟨907, .serve, 1, [⟨913, 1⟩]⟩,
  ⟨908, .serve, 1, [⟨914, 1⟩]⟩,
  ⟨909, .serve, 1, [⟨915, 1⟩]⟩,
  ⟨910, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨910, .wait, 1, [⟨918, 1⟩]⟩,
  ⟨911, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨911, .wait, 1, [⟨919, 1⟩]⟩,
  ⟨912, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨912, .wait, 1, [⟨920, 1⟩]⟩,
  ⟨913, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨913, .wait, 1, [⟨921, 1⟩]⟩,
  ⟨914, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨914, .wait, 1, [⟨922, 1⟩]⟩,
  ⟨915, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨915, .wait, 1, [⟨923, 1⟩]⟩,
  ⟨916, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨916, .wait, 1, [⟨924, 1⟩]⟩,
  ⟨917, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨917, .wait, 1, [⟨925, 1⟩]⟩,
  ⟨918, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨919, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨920, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨921, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨922, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨923, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨924, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨925, .serve, 1, [⟨926, 1⟩]⟩,
  ⟨926, .serve, 1, [⟨401, 1⟩]⟩,
  ⟨926, .wait, 1, [⟨927, 1⟩]⟩,
  ⟨927, .serve, 1, [⟨400, 1⟩]⟩]
def actionKeyCodes28 : List Nat := [1792, 1794, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1853, 1854]
def recoveryCode28 : List C3.Boundary.Table.Row := [
  ([7, 0, 1, 2, 2, 0, 6, 1, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 0, 6, 1, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 0, 9, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 3, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 1, 2, 2, 1, 6, 1, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 1, 2, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0])]
theorem block28_length : states28.length=32 := by decide
theorem block28_fields : states28.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields28 := by decide
theorem block28_codes : fields28.map mixedCode=nativeCodes28 := by decide
theorem block28_state_codes :
    states28.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes28 := by decide
theorem block28_native_codes_chain : nativeCodes28.IsChain (fun a b=>a<b) := by decide
theorem block28_faults : states28.all (fun s=>decide (s.fault=none))=true := by decide
theorem block28_bounds : states28.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block28_actions_length : actionRows28.length=47 := by decide
theorem block28_actions_ok : actionRows28.all (rowOK 944)=true := by decide
theorem block28_actions_expected :
    actionRows28.map (fun r=>(r.state,r.move))=expectedKeysAt 896 states28 := by decide
theorem block28_action_codes :
    actionRows28.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes28 := by decide
theorem block28_action_codes_chain : actionKeyCodes28.IsChain (fun a b=>a<b) := by decide
theorem block28_recovery : fields28.map recoveryRow=recoveryCode28 := by decide
theorem block28_recovery_decodes :
    recoveryCode28.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
