import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states22 : List C2.Live := [
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 1, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none }]
def fields22 : List (List Nat) := [
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0]]
def nativeCodes22 : List Nat := [20535570147615, 20535570148503, 20535572695287, 20535572696175, 20535578165367, 20535578166255, 20535578167143, 20535578168031, 20535784659999, 20535784660887, 20535784661775, 20535784662663, 20535992337336, 20535992338224, 20535992339112, 20535992340000, 20535992398608, 20535992399496, 20535992400384, 20535992401272, 20536198831968, 20536198832856, 20536198833744, 20536198834632, 20536198893240, 20536198894128, 20536198895016, 20536198895904, 21156942889767, 21156942890655, 21156942891543, 21156942892431]
def actionRows22 : List Row := [
  ⟨704, .serve, 2, [⟨637, 1⟩, ⟨757, 1⟩]⟩,
  ⟨705, .serve, 2, [⟨638, 1⟩, ⟨758, 1⟩]⟩,
  ⟨706, .serve, 2, [⟨636, 1⟩, ⟨756, 1⟩]⟩,
  ⟨707, .serve, 2, [⟨637, 1⟩, ⟨757, 1⟩]⟩,
  ⟨708, .serve, 1, [⟨716, 1⟩]⟩,
  ⟨708, .wait, 1, [⟨712, 1⟩]⟩,
  ⟨709, .serve, 1, [⟨717, 1⟩]⟩,
  ⟨709, .wait, 1, [⟨713, 1⟩]⟩,
  ⟨710, .serve, 1, [⟨718, 1⟩]⟩,
  ⟨710, .wait, 1, [⟨714, 1⟩]⟩,
  ⟨711, .serve, 1, [⟨719, 1⟩]⟩,
  ⟨711, .wait, 1, [⟨715, 1⟩]⟩,
  ⟨712, .serve, 1, [⟨720, 1⟩]⟩,
  ⟨713, .serve, 1, [⟨721, 1⟩]⟩,
  ⟨714, .serve, 1, [⟨722, 1⟩]⟩,
  ⟨715, .serve, 1, [⟨723, 1⟩]⟩,
  ⟨716, .serve, 1, [⟨578, 1⟩]⟩,
  ⟨716, .wait, 1, [⟨724, 1⟩]⟩,
  ⟨717, .serve, 1, [⟨579, 1⟩]⟩,
  ⟨717, .wait, 1, [⟨725, 1⟩]⟩,
  ⟨718, .serve, 1, [⟨580, 1⟩]⟩,
  ⟨718, .wait, 1, [⟨726, 1⟩]⟩,
  ⟨719, .serve, 1, [⟨581, 1⟩]⟩,
  ⟨719, .wait, 1, [⟨727, 1⟩]⟩,
  ⟨720, .serve, 1, [⟨577, 1⟩]⟩,
  ⟨720, .wait, 1, [⟨728, 1⟩]⟩,
  ⟨721, .serve, 1, [⟨578, 1⟩]⟩,
  ⟨721, .wait, 1, [⟨729, 1⟩]⟩,
  ⟨722, .serve, 1, [⟨579, 1⟩]⟩,
  ⟨722, .wait, 1, [⟨730, 1⟩]⟩,
  ⟨723, .serve, 1, [⟨580, 1⟩]⟩,
  ⟨723, .wait, 1, [⟨731, 1⟩]⟩,
  ⟨724, .serve, 1, [⟨577, 1⟩]⟩,
  ⟨725, .serve, 1, [⟨578, 1⟩]⟩,
  ⟨726, .serve, 1, [⟨579, 1⟩]⟩,
  ⟨727, .serve, 1, [⟨580, 1⟩]⟩,
  ⟨728, .serve, 1, [⟨576, 1⟩]⟩,
  ⟨729, .serve, 1, [⟨577, 1⟩]⟩,
  ⟨730, .serve, 1, [⟨578, 1⟩]⟩,
  ⟨731, .serve, 1, [⟨579, 1⟩]⟩,
  ⟨732, .serve, 1, [⟨740, 1⟩]⟩,
  ⟨732, .wait, 1, [⟨736, 1⟩]⟩,
  ⟨733, .serve, 1, [⟨741, 1⟩]⟩,
  ⟨733, .wait, 1, [⟨737, 1⟩]⟩,
  ⟨734, .serve, 1, [⟨742, 1⟩]⟩,
  ⟨734, .wait, 1, [⟨738, 1⟩]⟩,
  ⟨735, .serve, 1, [⟨743, 1⟩]⟩,
  ⟨735, .wait, 1, [⟨739, 1⟩]⟩]
def actionKeyCodes22 : List Nat := [1408, 1410, 1412, 1414, 1416, 1417, 1418, 1419, 1420, 1421, 1422, 1423, 1424, 1426, 1428, 1430, 1432, 1433, 1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1448, 1450, 1452, 1454, 1456, 1458, 1460, 1462, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471]
def recoveryCode22 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 1, 3, 1, 8, 0, 1, 2, 1, 3, 78, 0, 0, 0, 2, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 9, 0, 1, 2, 1, 3, 78, 0, 0, 0, 2, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 78, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 7, 0, 1, 2, 1, 3, 79, 0, 0, 0, 2, 1, 3, 79, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 1, 8, 0, 1, 2, 1, 3, 79, 0, 0, 0, 2, 1, 3, 79, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 1, 79, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 10, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 6, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 10, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 5, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 10, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0])]
theorem block22_length : states22.length=32 := by decide
theorem block22_fields : states22.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields22 := by decide
theorem block22_codes : fields22.map mixedCode=nativeCodes22 := by decide
theorem block22_state_codes :
    states22.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes22 := by decide
theorem block22_native_codes_chain : nativeCodes22.IsChain (fun a b=>a<b) := by decide
theorem block22_faults : states22.all (fun s=>decide (s.fault=none))=true := by decide
theorem block22_bounds : states22.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block22_actions_length : actionRows22.length=48 := by decide
theorem block22_actions_ok : actionRows22.all (rowOK 944)=true := by decide
theorem block22_actions_expected :
    actionRows22.map (fun r=>(r.state,r.move))=expectedKeysAt 704 states22 := by decide
theorem block22_action_codes :
    actionRows22.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes22 := by decide
theorem block22_action_codes_chain : actionKeyCodes22.IsChain (fun a b=>a<b) := by decide
theorem block22_recovery : fields22.map recoveryRow=recoveryCode22 := by decide
theorem block22_recovery_decodes :
    recoveryCode22.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
