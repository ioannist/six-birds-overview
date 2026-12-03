import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states02 : List C2.Live := [
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 0, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none }]
def fields02 : List (List Nat) := [
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]]
def nativeCodes02 : List Nat := [4889993438784, 4889993443779, 4890199865928, 4890199866816, 4890199867704, 4890199868592, 4890199869480, 4890199870368, 4890199871256, 4890199876251, 4890406309611, 4890612742083, 4892883500496, 4892883501384, 4892883502272, 4892883503160, 4892883504048, 4892883504936, 4892883505824, 4893089932968, 4893089933856, 4893089934744, 4893089935632, 4893089936520, 4893089937408, 4893089938296, 4893296376651, 4893502809123, 4967612378592, 4967612379480, 4967612380368, 4967612381256]
def actionRows02 : List Row := [
  ⟨64, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨64, .wait, 1, [⟨72, 1⟩]⟩,
  ⟨65, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨65, .wait, 1, [⟨73, 1⟩]⟩,
  ⟨66, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨67, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨68, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨69, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨70, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨71, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨72, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨73, .serve, 1, [⟨74, 1⟩]⟩,
  ⟨74, .serve, 1, [⟨661, 1⟩]⟩,
  ⟨74, .wait, 1, [⟨75, 1⟩]⟩,
  ⟨75, .serve, 1, [⟨660, 1⟩]⟩,
  ⟨76, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨76, .wait, 1, [⟨83, 1⟩]⟩,
  ⟨77, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨77, .wait, 1, [⟨84, 1⟩]⟩,
  ⟨78, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨78, .wait, 1, [⟨85, 1⟩]⟩,
  ⟨79, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨79, .wait, 1, [⟨86, 1⟩]⟩,
  ⟨80, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨80, .wait, 1, [⟨87, 1⟩]⟩,
  ⟨81, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨81, .wait, 1, [⟨88, 1⟩]⟩,
  ⟨82, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨82, .wait, 1, [⟨89, 1⟩]⟩,
  ⟨83, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨84, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨85, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨86, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨87, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨88, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨89, .serve, 1, [⟨90, 1⟩]⟩,
  ⟨90, .serve, 1, [⟨697, 1⟩]⟩,
  ⟨90, .wait, 1, [⟨91, 1⟩]⟩,
  ⟨91, .serve, 1, [⟨696, 1⟩]⟩,
  ⟨92, .serve, 1, [⟨77, 1⟩]⟩,
  ⟨92, .wait, 1, [⟨98, 1⟩]⟩,
  ⟨93, .serve, 1, [⟨78, 1⟩]⟩,
  ⟨93, .wait, 1, [⟨99, 1⟩]⟩,
  ⟨94, .serve, 1, [⟨79, 1⟩]⟩,
  ⟨94, .wait, 1, [⟨100, 1⟩]⟩,
  ⟨95, .serve, 1, [⟨80, 1⟩]⟩,
  ⟨95, .wait, 1, [⟨101, 1⟩]⟩]
def actionKeyCodes02 : List Nat := [128, 129, 130, 131, 132, 134, 136, 138, 140, 142, 144, 146, 148, 149, 150, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 168, 170, 172, 174, 176, 178, 180, 181, 182, 184, 185, 186, 187, 188, 189, 190, 191]
def recoveryCode02 : List C3.Boundary.Table.Row := [
  ([1, 0, 1, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([1, 0, 1, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([1, 0, 1, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 4, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 5, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 6, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([1, 0, 2, 1, 1, 0, 6, 0, 7, 0, 1, 1, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [1, 2, 1, 1, 0, 2, 1, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0])]
theorem block02_length : states02.length=32 := by decide
theorem block02_fields : states02.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields02 := by decide
theorem block02_codes : fields02.map mixedCode=nativeCodes02 := by decide
theorem block02_state_codes :
    states02.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes02 := by decide
theorem block02_native_codes_chain : nativeCodes02.IsChain (fun a b=>a<b) := by decide
theorem block02_faults : states02.all (fun s=>decide (s.fault=none))=true := by decide
theorem block02_bounds : states02.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block02_actions_length : actionRows02.length=47 := by decide
theorem block02_actions_ok : actionRows02.all (rowOK 944)=true := by decide
theorem block02_actions_expected :
    actionRows02.map (fun r=>(r.state,r.move))=expectedKeysAt 64 states02 := by decide
theorem block02_action_codes :
    actionRows02.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes02 := by decide
theorem block02_action_codes_chain : actionKeyCodes02.IsChain (fun a b=>a<b) := by decide
theorem block02_recovery : fields02.map recoveryRow=recoveryCode02 := by decide
theorem block02_recovery_decodes :
    recoveryCode02.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
