import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states04 : List C2.Live := [
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none }]
def fields04 : List (List Nat) := [
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]]
def nativeCodes04 : List Nat := [11809020363240, 11809020364128, 11809020365016, 11809020370011, 11809226803371, 11809433235843, 11811703994256, 11811703995144, 11811703996032, 11811703996920, 11811703997808, 11811703998696, 11811703999584, 11811910426728, 11811910427616, 11811910428504, 11811910429392, 11811910430280, 11811910431168, 11811910432056, 11812116870411, 11812323302883, 11840191799712, 11840191800600, 11840191801488, 11840191802376, 11840191803264, 11840191804152, 11840398232184, 11840398233072, 11840398233960, 11840398234848]
def actionRows04 : List Row := [
  ⟨128, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨129, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨130, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨131, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨132, .serve, 1, [⟨329, 1⟩]⟩,
  ⟨132, .wait, 1, [⟨133, 1⟩]⟩,
  ⟨133, .serve, 1, [⟨328, 1⟩]⟩,
  ⟨134, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨134, .wait, 1, [⟨141, 1⟩]⟩,
  ⟨135, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨135, .wait, 1, [⟨142, 1⟩]⟩,
  ⟨136, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨136, .wait, 1, [⟨143, 1⟩]⟩,
  ⟨137, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨137, .wait, 1, [⟨144, 1⟩]⟩,
  ⟨138, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨138, .wait, 1, [⟨145, 1⟩]⟩,
  ⟨139, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨139, .wait, 1, [⟨146, 1⟩]⟩,
  ⟨140, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨140, .wait, 1, [⟨147, 1⟩]⟩,
  ⟨141, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨142, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨143, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨144, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨145, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨146, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨147, .serve, 1, [⟨148, 1⟩]⟩,
  ⟨148, .serve, 1, [⟨365, 1⟩]⟩,
  ⟨148, .wait, 1, [⟨149, 1⟩]⟩,
  ⟨149, .serve, 1, [⟨364, 1⟩]⟩,
  ⟨150, .serve, 1, [⟨135, 1⟩]⟩,
  ⟨150, .wait, 1, [⟨156, 1⟩]⟩,
  ⟨151, .serve, 1, [⟨136, 1⟩]⟩,
  ⟨151, .wait, 1, [⟨157, 1⟩]⟩,
  ⟨152, .serve, 1, [⟨137, 1⟩]⟩,
  ⟨152, .wait, 1, [⟨158, 1⟩]⟩,
  ⟨153, .serve, 1, [⟨138, 1⟩]⟩,
  ⟨153, .wait, 1, [⟨159, 1⟩]⟩,
  ⟨154, .serve, 1, [⟨139, 1⟩]⟩,
  ⟨154, .wait, 1, [⟨160, 1⟩]⟩,
  ⟨155, .serve, 1, [⟨140, 1⟩]⟩,
  ⟨155, .wait, 1, [⟨161, 1⟩]⟩,
  ⟨156, .serve, 1, [⟨134, 1⟩]⟩,
  ⟨157, .serve, 1, [⟨135, 1⟩]⟩,
  ⟨158, .serve, 1, [⟨136, 1⟩]⟩,
  ⟨159, .serve, 1, [⟨137, 1⟩]⟩]
def actionKeyCodes04 : List Nat := [256, 258, 260, 262, 264, 265, 266, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 284, 286, 288, 290, 292, 294, 296, 297, 298, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 314, 316, 318]
def recoveryCode04 : List C3.Boundary.Table.Row := [
  ([3, 0, 2, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 9, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 3, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0])]
theorem block04_length : states04.length=32 := by decide
theorem block04_fields : states04.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields04 := by decide
theorem block04_codes : fields04.map mixedCode=nativeCodes04 := by decide
theorem block04_state_codes :
    states04.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes04 := by decide
theorem block04_native_codes_chain : nativeCodes04.IsChain (fun a b=>a<b) := by decide
theorem block04_faults : states04.all (fun s=>decide (s.fault=none))=true := by decide
theorem block04_bounds : states04.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block04_actions_length : actionRows04.length=47 := by decide
theorem block04_actions_ok : actionRows04.all (rowOK 944)=true := by decide
theorem block04_actions_expected :
    actionRows04.map (fun r=>(r.state,r.move))=expectedKeysAt 128 states04 := by decide
theorem block04_action_codes :
    actionRows04.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes04 := by decide
theorem block04_action_codes_chain : actionKeyCodes04.IsChain (fun a b=>a<b) := by decide
theorem block04_recovery : fields04.map recoveryRow=recoveryCode04 := by decide
theorem block04_recovery_decodes :
    recoveryCode04.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
