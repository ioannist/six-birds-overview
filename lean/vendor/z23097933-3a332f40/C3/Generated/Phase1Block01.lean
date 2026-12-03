import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states01 : List C2.Live := [
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none }]
def fields01 : List (List Nat) := [
  [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]]
def nativeCodes01 : List Nat := [4269041896011, 4269248328483, 4343357897952, 4343357898840, 4343357899728, 4343357900616, 4343357901504, 4343357902392, 4343564330424, 4343564331312, 4343564332200, 4343564333088, 4343564333976, 4343564334864, 4346247964992, 4346247965880, 4346247966768, 4346247967656, 4346247968544, 4346247969432, 4346454397464, 4346454398352, 4346454399240, 4346454400128, 4346454401016, 4346454401904, 4889993433456, 4889993434344, 4889993435232, 4889993436120, 4889993437008, 4889993437896]
def actionRows01 : List Row := [
  ⟨32, .serve, 1, [⟨625, 1⟩]⟩,
  ⟨32, .wait, 1, [⟨33, 1⟩]⟩,
  ⟨33, .serve, 1, [⟨624, 1⟩]⟩,
  ⟨34, .serve, 1, [⟨19, 1⟩]⟩,
  ⟨34, .wait, 1, [⟨40, 1⟩]⟩,
  ⟨35, .serve, 1, [⟨20, 1⟩]⟩,
  ⟨35, .wait, 1, [⟨41, 1⟩]⟩,
  ⟨36, .serve, 1, [⟨21, 1⟩]⟩,
  ⟨36, .wait, 1, [⟨42, 1⟩]⟩,
  ⟨37, .serve, 1, [⟨22, 1⟩]⟩,
  ⟨37, .wait, 1, [⟨43, 1⟩]⟩,
  ⟨38, .serve, 1, [⟨23, 1⟩]⟩,
  ⟨38, .wait, 1, [⟨44, 1⟩]⟩,
  ⟨39, .serve, 1, [⟨24, 1⟩]⟩,
  ⟨39, .wait, 1, [⟨45, 1⟩]⟩,
  ⟨40, .serve, 1, [⟨18, 1⟩]⟩,
  ⟨41, .serve, 1, [⟨19, 1⟩]⟩,
  ⟨42, .serve, 1, [⟨20, 1⟩]⟩,
  ⟨43, .serve, 1, [⟨21, 1⟩]⟩,
  ⟨44, .serve, 1, [⟨22, 1⟩]⟩,
  ⟨45, .serve, 1, [⟨23, 1⟩]⟩,
  ⟨46, .serve, 1, [⟨1, 1⟩]⟩,
  ⟨46, .wait, 1, [⟨52, 1⟩]⟩,
  ⟨47, .serve, 1, [⟨2, 1⟩]⟩,
  ⟨47, .wait, 1, [⟨53, 1⟩]⟩,
  ⟨48, .serve, 1, [⟨3, 1⟩]⟩,
  ⟨48, .wait, 1, [⟨54, 1⟩]⟩,
  ⟨49, .serve, 1, [⟨4, 1⟩]⟩,
  ⟨49, .wait, 1, [⟨55, 1⟩]⟩,
  ⟨50, .serve, 1, [⟨5, 1⟩]⟩,
  ⟨50, .wait, 1, [⟨56, 1⟩]⟩,
  ⟨51, .serve, 1, [⟨6, 1⟩]⟩,
  ⟨51, .wait, 1, [⟨57, 1⟩]⟩,
  ⟨52, .serve, 1, [⟨0, 1⟩]⟩,
  ⟨53, .serve, 1, [⟨1, 1⟩]⟩,
  ⟨54, .serve, 1, [⟨2, 1⟩]⟩,
  ⟨55, .serve, 1, [⟨3, 1⟩]⟩,
  ⟨56, .serve, 1, [⟨4, 1⟩]⟩,
  ⟨57, .serve, 1, [⟨5, 1⟩]⟩,
  ⟨58, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨58, .wait, 1, [⟨66, 1⟩]⟩,
  ⟨59, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨59, .wait, 1, [⟨67, 1⟩]⟩,
  ⟨60, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨60, .wait, 1, [⟨68, 1⟩]⟩,
  ⟨61, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨61, .wait, 1, [⟨69, 1⟩]⟩,
  ⟨62, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨62, .wait, 1, [⟨70, 1⟩]⟩,
  ⟨63, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨63, .wait, 1, [⟨71, 1⟩]⟩]
def actionKeyCodes01 : List Nat := [64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def recoveryCode01 : List C3.Boundary.Table.Row := [
  ([1, 0, 1, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 9, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 3, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 9, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 3, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [1, 1, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0])]
theorem block01_length : states01.length=32 := by decide
theorem block01_fields : states01.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields01 := by decide
theorem block01_codes : fields01.map mixedCode=nativeCodes01 := by decide
theorem block01_state_codes :
    states01.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes01 := by decide
theorem block01_native_codes_chain : nativeCodes01.IsChain (fun a b=>a<b) := by decide
theorem block01_faults : states01.all (fun s=>decide (s.fault=none))=true := by decide
theorem block01_bounds : states01.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block01_actions_length : actionRows01.length=51 := by decide
theorem block01_actions_ok : actionRows01.all (rowOK 944)=true := by decide
theorem block01_actions_expected :
    actionRows01.map (fun r=>(r.state,r.move))=expectedKeysAt 32 states01 := by decide
theorem block01_action_codes :
    actionRows01.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes01 := by decide
theorem block01_action_codes_chain : actionKeyCodes01.IsChain (fun a b=>a<b) := by decide
theorem block01_recovery : fields01.map recoveryRow=recoveryCode01 := by decide
theorem block01_recovery_decodes :
    recoveryCode01.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
