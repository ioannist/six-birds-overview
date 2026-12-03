import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states05 : List C2.Live := [
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none }]
def fields05 : List (List Nat) := [
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]]
def nativeCodes05 : List Nat := [11840398235736, 11840398236624, 11843081866752, 11843081867640, 11843081868528, 11843081869416, 11843081870304, 11843081871192, 11843288299224, 11843288300112, 11843288301000, 11843288301888, 11843288302776, 11843288303664, 12433068407856, 12433068408744, 12433068409632, 12433068410520, 12433068411408, 12433068412296, 12433068413184, 12433068418179, 12433274840328, 12433274841216, 12433274842104, 12433274842992, 12433274843880, 12433274844768, 12433274845656, 12433274850651, 12433481284011, 12433687716483]
def actionRows05 : List Row := [
  ⟨160, .serve, 1, [⟨138, 1⟩]⟩,
  ⟨161, .serve, 1, [⟨139, 1⟩]⟩,
  ⟨162, .serve, 1, [⟨117, 1⟩]⟩,
  ⟨162, .wait, 1, [⟨168, 1⟩]⟩,
  ⟨163, .serve, 1, [⟨118, 1⟩]⟩,
  ⟨163, .wait, 1, [⟨169, 1⟩]⟩,
  ⟨164, .serve, 1, [⟨119, 1⟩]⟩,
  ⟨164, .wait, 1, [⟨170, 1⟩]⟩,
  ⟨165, .serve, 1, [⟨120, 1⟩]⟩,
  ⟨165, .wait, 1, [⟨171, 1⟩]⟩,
  ⟨166, .serve, 1, [⟨121, 1⟩]⟩,
  ⟨166, .wait, 1, [⟨172, 1⟩]⟩,
  ⟨167, .serve, 1, [⟨122, 1⟩]⟩,
  ⟨167, .wait, 1, [⟨173, 1⟩]⟩,
  ⟨168, .serve, 1, [⟨116, 1⟩]⟩,
  ⟨169, .serve, 1, [⟨117, 1⟩]⟩,
  ⟨170, .serve, 1, [⟨118, 1⟩]⟩,
  ⟨171, .serve, 1, [⟨119, 1⟩]⟩,
  ⟨172, .serve, 1, [⟨120, 1⟩]⟩,
  ⟨173, .serve, 1, [⟨121, 1⟩]⟩,
  ⟨174, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨174, .wait, 1, [⟨182, 1⟩]⟩,
  ⟨175, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨175, .wait, 1, [⟨183, 1⟩]⟩,
  ⟨176, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨176, .wait, 1, [⟨184, 1⟩]⟩,
  ⟨177, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨177, .wait, 1, [⟨185, 1⟩]⟩,
  ⟨178, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨178, .wait, 1, [⟨186, 1⟩]⟩,
  ⟨179, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨179, .wait, 1, [⟨187, 1⟩]⟩,
  ⟨180, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨180, .wait, 1, [⟨188, 1⟩]⟩,
  ⟨181, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨181, .wait, 1, [⟨189, 1⟩]⟩,
  ⟨182, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨183, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨184, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨185, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨186, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨187, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨188, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨189, .serve, 1, [⟨190, 1⟩]⟩,
  ⟨190, .serve, 1, [⟨401, 1⟩]⟩,
  ⟨190, .wait, 1, [⟨191, 1⟩]⟩,
  ⟨191, .serve, 1, [⟨400, 1⟩]⟩]
def actionKeyCodes05 : List Nat := [320, 322, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 338, 340, 342, 344, 346, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 366, 368, 370, 372, 374, 376, 378, 380, 381, 382]
def recoveryCode05 : List C3.Boundary.Table.Row := [
  ([3, 0, 2, 1, 2, 0, 6, 1, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 9, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 3, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 3, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0])]
theorem block05_length : states05.length=32 := by decide
theorem block05_fields : states05.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields05 := by decide
theorem block05_codes : fields05.map mixedCode=nativeCodes05 := by decide
theorem block05_state_codes :
    states05.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes05 := by decide
theorem block05_native_codes_chain : nativeCodes05.IsChain (fun a b=>a<b) := by decide
theorem block05_faults : states05.all (fun s=>decide (s.fault=none))=true := by decide
theorem block05_bounds : states05.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block05_actions_length : actionRows05.length=47 := by decide
theorem block05_actions_ok : actionRows05.all (rowOK 944)=true := by decide
theorem block05_actions_expected :
    actionRows05.map (fun r=>(r.state,r.move))=expectedKeysAt 160 states05 := by decide
theorem block05_action_codes :
    actionRows05.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes05 := by decide
theorem block05_action_codes_chain : actionKeyCodes05.IsChain (fun a b=>a<b) := by decide
theorem block05_recovery : fields05.map recoveryRow=recoveryCode05 := by decide
theorem block05_recovery_decodes :
    recoveryCode05.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
