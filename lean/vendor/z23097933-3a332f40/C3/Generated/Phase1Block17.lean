import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states17 : List C2.Live := [
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none }]
def fields17 : List (List Nat) := [
  [5, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]]
def nativeCodes17 : List Nat := [17375289484056, 17375289489051, 17375495922411, 17375702354883, 17377973113296, 17377973114184, 17377973115072, 17377973115960, 17377973116848, 17377973117736, 17377973118624, 17378179545768, 17378179546656, 17378179547544, 17378179548432, 17378179549320, 17378179550208, 17378179551096, 17378385989451, 17378592421923, 17418021186912, 17418021187800, 17418021188688, 17418021189576, 17418021190464, 17418021191352, 17418227619384, 17418227620272, 17418227621160, 17418227622048, 17418227622936, 17418227623824]
def actionRows17 : List Row := [
  ⟨544, .serve, 1, [⟨546, 1⟩]⟩,
  ⟨545, .serve, 1, [⟨546, 1⟩]⟩,
  ⟨546, .serve, 1, [⟨661, 1⟩]⟩,
  ⟨546, .wait, 1, [⟨547, 1⟩]⟩,
  ⟨547, .serve, 1, [⟨660, 1⟩]⟩,
  ⟨548, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨548, .wait, 1, [⟨555, 1⟩]⟩,
  ⟨549, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨549, .wait, 1, [⟨556, 1⟩]⟩,
  ⟨550, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨550, .wait, 1, [⟨557, 1⟩]⟩,
  ⟨551, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨551, .wait, 1, [⟨558, 1⟩]⟩,
  ⟨552, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨552, .wait, 1, [⟨559, 1⟩]⟩,
  ⟨553, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨553, .wait, 1, [⟨560, 1⟩]⟩,
  ⟨554, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨554, .wait, 1, [⟨561, 1⟩]⟩,
  ⟨555, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨556, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨557, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨558, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨559, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨560, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨561, .serve, 1, [⟨562, 1⟩]⟩,
  ⟨562, .serve, 1, [⟨697, 1⟩]⟩,
  ⟨562, .wait, 1, [⟨563, 1⟩]⟩,
  ⟨563, .serve, 1, [⟨696, 1⟩]⟩,
  ⟨564, .serve, 1, [⟨549, 1⟩]⟩,
  ⟨564, .wait, 1, [⟨570, 1⟩]⟩,
  ⟨565, .serve, 1, [⟨550, 1⟩]⟩,
  ⟨565, .wait, 1, [⟨571, 1⟩]⟩,
  ⟨566, .serve, 1, [⟨551, 1⟩]⟩,
  ⟨566, .wait, 1, [⟨572, 1⟩]⟩,
  ⟨567, .serve, 1, [⟨552, 1⟩]⟩,
  ⟨567, .wait, 1, [⟨573, 1⟩]⟩,
  ⟨568, .serve, 1, [⟨553, 1⟩]⟩,
  ⟨568, .wait, 1, [⟨574, 1⟩]⟩,
  ⟨569, .serve, 1, [⟨554, 1⟩]⟩,
  ⟨569, .wait, 1, [⟨575, 1⟩]⟩,
  ⟨570, .serve, 1, [⟨548, 1⟩]⟩,
  ⟨571, .serve, 1, [⟨549, 1⟩]⟩,
  ⟨572, .serve, 1, [⟨550, 1⟩]⟩,
  ⟨573, .serve, 1, [⟨551, 1⟩]⟩,
  ⟨574, .serve, 1, [⟨552, 1⟩]⟩,
  ⟨575, .serve, 1, [⟨553, 1⟩]⟩]
def actionKeyCodes17 : List Nat := [1088, 1090, 1092, 1093, 1094, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1125, 1126, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1142, 1144, 1146, 1148, 1150]
def recoveryCode17 : List C3.Boundary.Table.Row := [
  ([5, 0, 1, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [5, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [5, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [5, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [5, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 9, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 3, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 1, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0])]
theorem block17_length : states17.length=32 := by decide
theorem block17_fields : states17.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields17 := by decide
theorem block17_codes : fields17.map mixedCode=nativeCodes17 := by decide
theorem block17_state_codes :
    states17.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes17 := by decide
theorem block17_native_codes_chain : nativeCodes17.IsChain (fun a b=>a<b) := by decide
theorem block17_faults : states17.all (fun s=>decide (s.fault=none))=true := by decide
theorem block17_bounds : states17.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block17_actions_length : actionRows17.length=47 := by decide
theorem block17_actions_ok : actionRows17.all (rowOK 944)=true := by decide
theorem block17_actions_expected :
    actionRows17.map (fun r=>(r.state,r.move))=expectedKeysAt 544 states17 := by decide
theorem block17_action_codes :
    actionRows17.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes17 := by decide
theorem block17_action_codes_chain : actionKeyCodes17.IsChain (fun a b=>a<b) := by decide
theorem block17_recovery : fields17.map recoveryRow=recoveryCode17 := by decide
theorem block17_recovery_decodes :
    recoveryCode17.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
