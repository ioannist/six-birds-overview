import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states06 : List C2.Live := [
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none }]
def fields06 : List (List Nat) := [
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [3, 4, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]]
def nativeCodes06 : List Nat := [12435958474896, 12435958475784, 12435958476672, 12435958477560, 12435958478448, 12435958479336, 12435958480224, 12436164907368, 12436164908256, 12436164909144, 12436164910032, 12436164910920, 12436164911808, 12436164912696, 12436371351051, 12436577783523, 12464446280352, 12464446281240, 12464446282128, 12464446283016, 12464446283904, 12464446284792, 12464652712824, 12464652713712, 12464652714600, 12464652715488, 12464652716376, 12464652717264, 12467336347392, 12467336348280, 12467336349168, 12467336350056]
def actionRows06 : List Row := [
  ⟨192, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨192, .wait, 1, [⟨199, 1⟩]⟩,
  ⟨193, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨193, .wait, 1, [⟨200, 1⟩]⟩,
  ⟨194, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨194, .wait, 1, [⟨201, 1⟩]⟩,
  ⟨195, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨195, .wait, 1, [⟨202, 1⟩]⟩,
  ⟨196, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨196, .wait, 1, [⟨203, 1⟩]⟩,
  ⟨197, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨197, .wait, 1, [⟨204, 1⟩]⟩,
  ⟨198, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨198, .wait, 1, [⟨205, 1⟩]⟩,
  ⟨199, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨200, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨201, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨202, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨203, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨204, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨205, .serve, 1, [⟨206, 1⟩]⟩,
  ⟨206, .serve, 1, [⟨437, 1⟩]⟩,
  ⟨206, .wait, 1, [⟨207, 1⟩]⟩,
  ⟨207, .serve, 1, [⟨436, 1⟩]⟩,
  ⟨208, .serve, 1, [⟨193, 1⟩]⟩,
  ⟨208, .wait, 1, [⟨214, 1⟩]⟩,
  ⟨209, .serve, 1, [⟨194, 1⟩]⟩,
  ⟨209, .wait, 1, [⟨215, 1⟩]⟩,
  ⟨210, .serve, 1, [⟨195, 1⟩]⟩,
  ⟨210, .wait, 1, [⟨216, 1⟩]⟩,
  ⟨211, .serve, 1, [⟨196, 1⟩]⟩,
  ⟨211, .wait, 1, [⟨217, 1⟩]⟩,
  ⟨212, .serve, 1, [⟨197, 1⟩]⟩,
  ⟨212, .wait, 1, [⟨218, 1⟩]⟩,
  ⟨213, .serve, 1, [⟨198, 1⟩]⟩,
  ⟨213, .wait, 1, [⟨219, 1⟩]⟩,
  ⟨214, .serve, 1, [⟨192, 1⟩]⟩,
  ⟨215, .serve, 1, [⟨193, 1⟩]⟩,
  ⟨216, .serve, 1, [⟨194, 1⟩]⟩,
  ⟨217, .serve, 1, [⟨195, 1⟩]⟩,
  ⟨218, .serve, 1, [⟨196, 1⟩]⟩,
  ⟨219, .serve, 1, [⟨197, 1⟩]⟩,
  ⟨220, .serve, 1, [⟨175, 1⟩]⟩,
  ⟨220, .wait, 1, [⟨226, 1⟩]⟩,
  ⟨221, .serve, 1, [⟨176, 1⟩]⟩,
  ⟨221, .wait, 1, [⟨227, 1⟩]⟩,
  ⟨222, .serve, 1, [⟨177, 1⟩]⟩,
  ⟨222, .wait, 1, [⟨228, 1⟩]⟩,
  ⟨223, .serve, 1, [⟨178, 1⟩]⟩,
  ⟨223, .wait, 1, [⟨229, 1⟩]⟩]
def actionKeyCodes06 : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 400, 402, 404, 406, 408, 410, 412, 413, 414, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 430, 432, 434, 436, 438, 440, 441, 442, 443, 444, 445, 446, 447]
def recoveryCode06 : List C3.Boundary.Table.Row := [
  ([3, 0, 2, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [3, 4, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 0, 9, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 3, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 0, 6, 1, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 1, 2, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0])]
theorem block06_length : states06.length=32 := by decide
theorem block06_fields : states06.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields06 := by decide
theorem block06_codes : fields06.map mixedCode=nativeCodes06 := by decide
theorem block06_state_codes :
    states06.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes06 := by decide
theorem block06_native_codes_chain : nativeCodes06.IsChain (fun a b=>a<b) := by decide
theorem block06_faults : states06.all (fun s=>decide (s.fault=none))=true := by decide
theorem block06_bounds : states06.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block06_actions_length : actionRows06.length=50 := by decide
theorem block06_actions_ok : actionRows06.all (rowOK 944)=true := by decide
theorem block06_actions_expected :
    actionRows06.map (fun r=>(r.state,r.move))=expectedKeysAt 192 states06 := by decide
theorem block06_action_codes :
    actionRows06.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes06 := by decide
theorem block06_action_codes_chain : actionKeyCodes06.IsChain (fun a b=>a<b) := by decide
theorem block06_recovery : fields06.map recoveryRow=recoveryCode06 := by decide
theorem block06_recovery_decodes :
    recoveryCode06.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
