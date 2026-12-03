import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states03 : List C2.Live := [
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none }]
def fields03 : List (List Nat) := [
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]]
def nativeCodes03 : List Nat := [4967612382144, 4967612383032, 4967818811064, 4967818811952, 4967818812840, 4967818813728, 4967818814616, 4967818815504, 4970502445632, 4970502446520, 4970502447408, 4970502448296, 4970502449184, 4970502450072, 4970708878104, 4970708878992, 4970708879880, 4970708880768, 4970708881656, 4970708882544, 11808813927216, 11808813928104, 11808813928992, 11808813929880, 11808813930768, 11808813931656, 11808813932544, 11808813937539, 11809020359688, 11809020360576, 11809020361464, 11809020362352]
def actionRows03 : List Row := [
  ⟨96, .serve, 1, [⟨81, 1⟩]⟩,
  ⟨96, .wait, 1, [⟨102, 1⟩]⟩,
  ⟨97, .serve, 1, [⟨82, 1⟩]⟩,
  ⟨97, .wait, 1, [⟨103, 1⟩]⟩,
  ⟨98, .serve, 1, [⟨76, 1⟩]⟩,
  ⟨99, .serve, 1, [⟨77, 1⟩]⟩,
  ⟨100, .serve, 1, [⟨78, 1⟩]⟩,
  ⟨101, .serve, 1, [⟨79, 1⟩]⟩,
  ⟨102, .serve, 1, [⟨80, 1⟩]⟩,
  ⟨103, .serve, 1, [⟨81, 1⟩]⟩,
  ⟨104, .serve, 1, [⟨59, 1⟩]⟩,
  ⟨104, .wait, 1, [⟨110, 1⟩]⟩,
  ⟨105, .serve, 1, [⟨60, 1⟩]⟩,
  ⟨105, .wait, 1, [⟨111, 1⟩]⟩,
  ⟨106, .serve, 1, [⟨61, 1⟩]⟩,
  ⟨106, .wait, 1, [⟨112, 1⟩]⟩,
  ⟨107, .serve, 1, [⟨62, 1⟩]⟩,
  ⟨107, .wait, 1, [⟨113, 1⟩]⟩,
  ⟨108, .serve, 1, [⟨63, 1⟩]⟩,
  ⟨108, .wait, 1, [⟨114, 1⟩]⟩,
  ⟨109, .serve, 1, [⟨64, 1⟩]⟩,
  ⟨109, .wait, 1, [⟨115, 1⟩]⟩,
  ⟨110, .serve, 1, [⟨58, 1⟩]⟩,
  ⟨111, .serve, 1, [⟨59, 1⟩]⟩,
  ⟨112, .serve, 1, [⟨60, 1⟩]⟩,
  ⟨113, .serve, 1, [⟨61, 1⟩]⟩,
  ⟨114, .serve, 1, [⟨62, 1⟩]⟩,
  ⟨115, .serve, 1, [⟨63, 1⟩]⟩,
  ⟨116, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨116, .wait, 1, [⟨124, 1⟩]⟩,
  ⟨117, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨117, .wait, 1, [⟨125, 1⟩]⟩,
  ⟨118, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨118, .wait, 1, [⟨126, 1⟩]⟩,
  ⟨119, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨119, .wait, 1, [⟨127, 1⟩]⟩,
  ⟨120, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨120, .wait, 1, [⟨128, 1⟩]⟩,
  ⟨121, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨121, .wait, 1, [⟨129, 1⟩]⟩,
  ⟨122, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨122, .wait, 1, [⟨130, 1⟩]⟩,
  ⟨123, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨123, .wait, 1, [⟨131, 1⟩]⟩,
  ⟨124, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨125, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨126, .serve, 1, [⟨132, 1⟩]⟩,
  ⟨127, .serve, 1, [⟨132, 1⟩]⟩]
def actionKeyCodes03 : List Nat := [192, 193, 194, 195, 196, 198, 200, 202, 204, 206, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 226, 228, 230, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254]
def recoveryCode03 : List C3.Boundary.Table.Row := [
  ([1, 0, 2, 1, 1, 0, 6, 0, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 9, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 3, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 1, 8, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 0, 9, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 3, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 1, 6, 1, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 3, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0])]
theorem block03_length : states03.length=32 := by decide
theorem block03_fields : states03.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields03 := by decide
theorem block03_codes : fields03.map mixedCode=nativeCodes03 := by decide
theorem block03_state_codes :
    states03.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes03 := by decide
theorem block03_native_codes_chain : nativeCodes03.IsChain (fun a b=>a<b) := by decide
theorem block03_faults : states03.all (fun s=>decide (s.fault=none))=true := by decide
theorem block03_bounds : states03.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block03_actions_length : actionRows03.length=48 := by decide
theorem block03_actions_ok : actionRows03.all (rowOK 944)=true := by decide
theorem block03_actions_expected :
    actionRows03.map (fun r=>(r.state,r.move))=expectedKeysAt 96 states03 := by decide
theorem block03_action_codes :
    actionRows03.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes03 := by decide
theorem block03_action_codes_chain : actionKeyCodes03.IsChain (fun a b=>a<b) := by decide
theorem block03_recovery : fields03.map recoveryRow=recoveryCode03 := by decide
theorem block03_recovery_decodes :
    recoveryCode03.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
