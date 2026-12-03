import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states18 : List C2.Live := [
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 0, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 0, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none }]
def fields18 : List (List Nat) := [
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0]]
def nativeCodes18 : List Nat := [17420911253952, 17420911254840, 17420911255728, 17420911256616, 17420911257504, 17420911258392, 17421117686424, 17421117687312, 17421117688200, 17421117689088, 17421117689976, 17421117690864, 19907622804867, 19907622805755, 19907831785899, 19907831786787, 19908191133303, 19908191134191, 19908193680975, 19908193681863, 19908400114335, 19908400115223, 19908402662007, 19908402662895, 19908433306887, 19908433307775, 19908433308663, 19908433309551, 19908639801519, 19908639802407, 19908639803295, 19908639804183]
def actionRows18 : List Row := [
  ⟨576, .serve, 1, [⟨531, 1⟩]⟩,
  ⟨576, .wait, 1, [⟨582, 1⟩]⟩,
  ⟨577, .serve, 1, [⟨532, 1⟩]⟩,
  ⟨577, .wait, 1, [⟨583, 1⟩]⟩,
  ⟨578, .serve, 1, [⟨533, 1⟩]⟩,
  ⟨578, .wait, 1, [⟨584, 1⟩]⟩,
  ⟨579, .serve, 1, [⟨534, 1⟩]⟩,
  ⟨579, .wait, 1, [⟨585, 1⟩]⟩,
  ⟨580, .serve, 1, [⟨535, 1⟩]⟩,
  ⟨580, .wait, 1, [⟨586, 1⟩]⟩,
  ⟨581, .serve, 1, [⟨536, 1⟩]⟩,
  ⟨581, .wait, 1, [⟨587, 1⟩]⟩,
  ⟨582, .serve, 1, [⟨530, 1⟩]⟩,
  ⟨583, .serve, 1, [⟨531, 1⟩]⟩,
  ⟨584, .serve, 1, [⟨532, 1⟩]⟩,
  ⟨585, .serve, 1, [⟨533, 1⟩]⟩,
  ⟨586, .serve, 1, [⟨534, 1⟩]⟩,
  ⟨587, .serve, 1, [⟨535, 1⟩]⟩,
  ⟨588, .serve, 1, [⟨592, 1⟩]⟩,
  ⟨588, .wait, 1, [⟨590, 1⟩]⟩,
  ⟨589, .serve, 1, [⟨593, 1⟩]⟩,
  ⟨589, .wait, 1, [⟨591, 1⟩]⟩,
  ⟨590, .serve, 1, [⟨594, 1⟩]⟩,
  ⟨591, .serve, 1, [⟨595, 1⟩]⟩,
  ⟨592, .serve, 4, [⟨674, 1⟩, ⟨782, 3⟩]⟩,
  ⟨592, .wait, 1, [⟨596, 1⟩]⟩,
  ⟨593, .serve, 4, [⟨675, 1⟩, ⟨783, 3⟩]⟩,
  ⟨593, .wait, 1, [⟨597, 1⟩]⟩,
  ⟨594, .serve, 4, [⟨673, 1⟩, ⟨781, 3⟩]⟩,
  ⟨594, .wait, 1, [⟨598, 1⟩]⟩,
  ⟨595, .serve, 4, [⟨674, 1⟩, ⟨782, 3⟩]⟩,
  ⟨595, .wait, 1, [⟨599, 1⟩]⟩,
  ⟨596, .serve, 4, [⟨673, 1⟩, ⟨781, 3⟩]⟩,
  ⟨597, .serve, 4, [⟨674, 1⟩, ⟨782, 3⟩]⟩,
  ⟨598, .serve, 4, [⟨672, 1⟩, ⟨780, 3⟩]⟩,
  ⟨599, .serve, 4, [⟨673, 1⟩, ⟨781, 3⟩]⟩,
  ⟨600, .serve, 1, [⟨608, 1⟩]⟩,
  ⟨600, .wait, 1, [⟨604, 1⟩]⟩,
  ⟨601, .serve, 1, [⟨609, 1⟩]⟩,
  ⟨601, .wait, 1, [⟨605, 1⟩]⟩,
  ⟨602, .serve, 1, [⟨610, 1⟩]⟩,
  ⟨602, .wait, 1, [⟨606, 1⟩]⟩,
  ⟨603, .serve, 1, [⟨611, 1⟩]⟩,
  ⟨603, .wait, 1, [⟨607, 1⟩]⟩,
  ⟨604, .serve, 1, [⟨612, 1⟩]⟩,
  ⟨605, .serve, 1, [⟨613, 1⟩]⟩,
  ⟨606, .serve, 1, [⟨614, 1⟩]⟩,
  ⟨607, .serve, 1, [⟨615, 1⟩]⟩]
def actionKeyCodes18 : List Nat := [1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1166, 1168, 1170, 1172, 1174, 1176, 1177, 1178, 1179, 1180, 1182, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1194, 1196, 1198, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1210, 1212, 1214]
def recoveryCode18 : List C3.Boundary.Table.Row := [
  ([5, 0, 1, 2, 1, 1, 6, 0, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 0, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 0, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 0, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 0, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 0, 9, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 3, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 4, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 5, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 6, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 7, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 1, 6, 1, 8, 0, 1, 2, 1, 6, 0, 0, 0, 0, 2, 1, 6, 0, 0, 0, 0, 0, 1, 1, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [5, 2, 1, 1, 0, 1, 2, 1, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 0, 9, 0, 1, 2, 0, 2, 6, 0, 1, 0, 1, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 0, 10, 0, 1, 2, 0, 2, 6, 0, 1, 0, 1, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 1, 8, 0, 1, 2, 0, 2, 7, 0, 1, 0, 1, 0, 2, 7, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 1, 9, 0, 1, 2, 0, 2, 7, 0, 1, 0, 1, 0, 2, 7, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 9, 0, 1, 2, 0, 3, 67, 0, 0, 0, 1, 0, 3, 67, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 10, 0, 1, 2, 0, 3, 67, 0, 0, 0, 1, 0, 3, 67, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 8, 0, 1, 2, 0, 3, 68, 0, 0, 0, 1, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 9, 0, 1, 2, 0, 3, 68, 0, 0, 0, 1, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 8, 0, 1, 2, 0, 3, 68, 0, 0, 0, 1, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 9, 0, 1, 2, 0, 3, 68, 0, 0, 0, 1, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 7, 0, 1, 2, 0, 3, 69, 0, 0, 0, 1, 0, 3, 69, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 8, 0, 1, 2, 0, 3, 69, 0, 0, 0, 1, 0, 3, 69, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 10, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 6, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0])]
theorem block18_length : states18.length=32 := by decide
theorem block18_fields : states18.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields18 := by decide
theorem block18_codes : fields18.map mixedCode=nativeCodes18 := by decide
theorem block18_state_codes :
    states18.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes18 := by decide
theorem block18_native_codes_chain : nativeCodes18.IsChain (fun a b=>a<b) := by decide
theorem block18_faults : states18.all (fun s=>decide (s.fault=none))=true := by decide
theorem block18_bounds : states18.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block18_actions_length : actionRows18.length=48 := by decide
theorem block18_actions_ok : actionRows18.all (rowOK 944)=true := by decide
theorem block18_actions_expected :
    actionRows18.map (fun r=>(r.state,r.move))=expectedKeysAt 576 states18 := by decide
theorem block18_action_codes :
    actionRows18.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes18 := by decide
theorem block18_action_codes_chain : actionKeyCodes18.IsChain (fun a b=>a<b) := by decide
theorem block18_recovery : fields18.map recoveryRow=recoveryCode18 := by decide
theorem block18_recovery_decodes :
    recoveryCode18.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
