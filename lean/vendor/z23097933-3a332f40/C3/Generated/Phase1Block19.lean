import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states19 : List C2.Live := [
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 0, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 0, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none }]
def fields19 : List (List Nat) := [
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0]]
def nativeCodes19 : List Nat := [19908847478856, 19908847479744, 19908847480632, 19908847481520, 19908847540128, 19908847541016, 19908847541904, 19908847542792, 19909053973488, 19909053974376, 19909053975264, 19909053976152, 19909054034760, 19909054035648, 19909054036536, 19909054037424, 19910538357507, 19910538358395, 19910747338539, 19910747339427, 19911106685943, 19911106686831, 19911109233615, 19911109234503, 19911315666975, 19911315667863, 19911318214647, 19911318215535, 19911323684727, 19911323685615, 19911323686503, 19911323687391]
def actionRows19 : List Row := [
  ⟨608, .serve, 1, [⟨508, 1⟩]⟩,
  ⟨608, .wait, 1, [⟨616, 1⟩]⟩,
  ⟨609, .serve, 1, [⟨509, 1⟩]⟩,
  ⟨609, .wait, 1, [⟨617, 1⟩]⟩,
  ⟨610, .serve, 1, [⟨510, 1⟩]⟩,
  ⟨610, .wait, 1, [⟨618, 1⟩]⟩,
  ⟨611, .serve, 1, [⟨511, 1⟩]⟩,
  ⟨611, .wait, 1, [⟨619, 1⟩]⟩,
  ⟨612, .serve, 1, [⟨507, 1⟩]⟩,
  ⟨612, .wait, 1, [⟨620, 1⟩]⟩,
  ⟨613, .serve, 1, [⟨508, 1⟩]⟩,
  ⟨613, .wait, 1, [⟨621, 1⟩]⟩,
  ⟨614, .serve, 1, [⟨509, 1⟩]⟩,
  ⟨614, .wait, 1, [⟨622, 1⟩]⟩,
  ⟨615, .serve, 1, [⟨510, 1⟩]⟩,
  ⟨615, .wait, 1, [⟨623, 1⟩]⟩,
  ⟨616, .serve, 1, [⟨507, 1⟩]⟩,
  ⟨617, .serve, 1, [⟨508, 1⟩]⟩,
  ⟨618, .serve, 1, [⟨509, 1⟩]⟩,
  ⟨619, .serve, 1, [⟨510, 1⟩]⟩,
  ⟨620, .serve, 1, [⟨506, 1⟩]⟩,
  ⟨621, .serve, 1, [⟨507, 1⟩]⟩,
  ⟨622, .serve, 1, [⟨508, 1⟩]⟩,
  ⟨623, .serve, 1, [⟨509, 1⟩]⟩,
  ⟨624, .serve, 1, [⟨628, 1⟩]⟩,
  ⟨624, .wait, 1, [⟨626, 1⟩]⟩,
  ⟨625, .serve, 1, [⟨629, 1⟩]⟩,
  ⟨625, .wait, 1, [⟨627, 1⟩]⟩,
  ⟨626, .serve, 1, [⟨630, 1⟩]⟩,
  ⟨627, .serve, 1, [⟨631, 1⟩]⟩,
  ⟨628, .serve, 4, [⟨710, 1⟩, ⟨806, 3⟩]⟩,
  ⟨628, .wait, 1, [⟨632, 1⟩]⟩,
  ⟨629, .serve, 4, [⟨711, 1⟩, ⟨807, 3⟩]⟩,
  ⟨629, .wait, 1, [⟨633, 1⟩]⟩,
  ⟨630, .serve, 4, [⟨709, 1⟩, ⟨805, 3⟩]⟩,
  ⟨630, .wait, 1, [⟨634, 1⟩]⟩,
  ⟨631, .serve, 4, [⟨710, 1⟩, ⟨806, 3⟩]⟩,
  ⟨631, .wait, 1, [⟨635, 1⟩]⟩,
  ⟨632, .serve, 4, [⟨709, 1⟩, ⟨805, 3⟩]⟩,
  ⟨633, .serve, 4, [⟨710, 1⟩, ⟨806, 3⟩]⟩,
  ⟨634, .serve, 4, [⟨708, 1⟩, ⟨804, 3⟩]⟩,
  ⟨635, .serve, 4, [⟨709, 1⟩, ⟨805, 3⟩]⟩,
  ⟨636, .serve, 1, [⟨644, 1⟩]⟩,
  ⟨636, .wait, 1, [⟨640, 1⟩]⟩,
  ⟨637, .serve, 1, [⟨645, 1⟩]⟩,
  ⟨637, .wait, 1, [⟨641, 1⟩]⟩,
  ⟨638, .serve, 1, [⟨646, 1⟩]⟩,
  ⟨638, .wait, 1, [⟨642, 1⟩]⟩,
  ⟨639, .serve, 1, [⟨647, 1⟩]⟩,
  ⟨639, .wait, 1, [⟨643, 1⟩]⟩]
def actionKeyCodes19 : List Nat := [1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1234, 1236, 1238, 1240, 1242, 1244, 1246, 1248, 1249, 1250, 1251, 1252, 1254, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1266, 1268, 1270, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279]
def recoveryCode19 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 10, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 5, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 0, 9, 0, 1, 2, 1, 2, 16, 0, 1, 0, 1, 1, 2, 16, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 0, 10, 0, 1, 2, 1, 2, 16, 0, 1, 0, 1, 1, 2, 16, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 1, 8, 0, 1, 2, 1, 2, 17, 0, 1, 0, 1, 1, 2, 17, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 1, 9, 0, 1, 2, 1, 2, 17, 0, 1, 0, 1, 1, 2, 17, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 9, 0, 1, 2, 1, 3, 77, 0, 0, 0, 1, 1, 3, 77, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 10, 0, 1, 2, 1, 3, 77, 0, 0, 0, 1, 1, 3, 77, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 8, 0, 1, 2, 1, 3, 78, 0, 0, 0, 1, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 9, 0, 1, 2, 1, 3, 78, 0, 0, 0, 1, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 8, 0, 1, 2, 1, 3, 78, 0, 0, 0, 1, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 9, 0, 1, 2, 1, 3, 78, 0, 0, 0, 1, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 7, 0, 1, 2, 1, 3, 79, 0, 0, 0, 1, 1, 3, 79, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 8, 0, 1, 2, 1, 3, 79, 0, 0, 0, 1, 1, 3, 79, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 10, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0])]
theorem block19_length : states19.length=32 := by decide
theorem block19_fields : states19.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields19 := by decide
theorem block19_codes : fields19.map mixedCode=nativeCodes19 := by decide
theorem block19_state_codes :
    states19.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes19 := by decide
theorem block19_native_codes_chain : nativeCodes19.IsChain (fun a b=>a<b) := by decide
theorem block19_faults : states19.all (fun s=>decide (s.fault=none))=true := by decide
theorem block19_bounds : states19.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block19_actions_length : actionRows19.length=50 := by decide
theorem block19_actions_ok : actionRows19.all (rowOK 944)=true := by decide
theorem block19_actions_expected :
    actionRows19.map (fun r=>(r.state,r.move))=expectedKeysAt 608 states19 := by decide
theorem block19_action_codes :
    actionRows19.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes19 := by decide
theorem block19_action_codes_chain : actionKeyCodes19.IsChain (fun a b=>a<b) := by decide
theorem block19_recovery : fields19.map recoveryRow=recoveryCode19 := by decide
theorem block19_recovery_decodes :
    recoveryCode19.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
