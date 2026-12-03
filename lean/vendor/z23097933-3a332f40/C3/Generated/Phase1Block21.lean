import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states21 : List C2.Live := [
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 0, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 0, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 1, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none }]
def fields21 : List (List Nat) := [
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0]]
def nativeCodes21 : List Nat := [20532687787527, 20532687788415, 20532687789303, 20532687790191, 20532894282159, 20532894283047, 20532894283935, 20532894284823, 20533101959496, 20533101960384, 20533101961272, 20533101962160, 20533102020768, 20533102021656, 20533102022544, 20533102023432, 20533308454128, 20533308455016, 20533308455904, 20533308456792, 20533308515400, 20533308516288, 20533308517176, 20533308518064, 20534792838147, 20534792839035, 20535001819179, 20535001820067, 20535361166583, 20535361167471, 20535363714255, 20535363715143]
def actionRows21 : List Row := [
  ⟨672, .serve, 1, [⟨680, 1⟩]⟩,
  ⟨672, .wait, 1, [⟨676, 1⟩]⟩,
  ⟨673, .serve, 1, [⟨681, 1⟩]⟩,
  ⟨673, .wait, 1, [⟨677, 1⟩]⟩,
  ⟨674, .serve, 1, [⟨682, 1⟩]⟩,
  ⟨674, .wait, 1, [⟨678, 1⟩]⟩,
  ⟨675, .serve, 1, [⟨683, 1⟩]⟩,
  ⟨675, .wait, 1, [⟨679, 1⟩]⟩,
  ⟨676, .serve, 1, [⟨684, 1⟩]⟩,
  ⟨677, .serve, 1, [⟨685, 1⟩]⟩,
  ⟨678, .serve, 1, [⟨686, 1⟩]⟩,
  ⟨679, .serve, 1, [⟨687, 1⟩]⟩,
  ⟨680, .serve, 1, [⟨566, 1⟩]⟩,
  ⟨680, .wait, 1, [⟨688, 1⟩]⟩,
  ⟨681, .serve, 1, [⟨567, 1⟩]⟩,
  ⟨681, .wait, 1, [⟨689, 1⟩]⟩,
  ⟨682, .serve, 1, [⟨568, 1⟩]⟩,
  ⟨682, .wait, 1, [⟨690, 1⟩]⟩,
  ⟨683, .serve, 1, [⟨569, 1⟩]⟩,
  ⟨683, .wait, 1, [⟨691, 1⟩]⟩,
  ⟨684, .serve, 1, [⟨565, 1⟩]⟩,
  ⟨684, .wait, 1, [⟨692, 1⟩]⟩,
  ⟨685, .serve, 1, [⟨566, 1⟩]⟩,
  ⟨685, .wait, 1, [⟨693, 1⟩]⟩,
  ⟨686, .serve, 1, [⟨567, 1⟩]⟩,
  ⟨686, .wait, 1, [⟨694, 1⟩]⟩,
  ⟨687, .serve, 1, [⟨568, 1⟩]⟩,
  ⟨687, .wait, 1, [⟨695, 1⟩]⟩,
  ⟨688, .serve, 1, [⟨565, 1⟩]⟩,
  ⟨689, .serve, 1, [⟨566, 1⟩]⟩,
  ⟨690, .serve, 1, [⟨567, 1⟩]⟩,
  ⟨691, .serve, 1, [⟨568, 1⟩]⟩,
  ⟨692, .serve, 1, [⟨564, 1⟩]⟩,
  ⟨693, .serve, 1, [⟨565, 1⟩]⟩,
  ⟨694, .serve, 1, [⟨566, 1⟩]⟩,
  ⟨695, .serve, 1, [⟨567, 1⟩]⟩,
  ⟨696, .serve, 1, [⟨700, 1⟩]⟩,
  ⟨696, .wait, 1, [⟨698, 1⟩]⟩,
  ⟨697, .serve, 1, [⟨701, 1⟩]⟩,
  ⟨697, .wait, 1, [⟨699, 1⟩]⟩,
  ⟨698, .serve, 1, [⟨702, 1⟩]⟩,
  ⟨699, .serve, 1, [⟨703, 1⟩]⟩,
  ⟨700, .serve, 2, [⟨638, 1⟩, ⟨758, 1⟩]⟩,
  ⟨700, .wait, 1, [⟨704, 1⟩]⟩,
  ⟨701, .serve, 2, [⟨639, 1⟩, ⟨759, 1⟩]⟩,
  ⟨701, .wait, 1, [⟨705, 1⟩]⟩,
  ⟨702, .serve, 2, [⟨637, 1⟩, ⟨757, 1⟩]⟩,
  ⟨702, .wait, 1, [⟨706, 1⟩]⟩,
  ⟨703, .serve, 2, [⟨638, 1⟩, ⟨758, 1⟩]⟩,
  ⟨703, .wait, 1, [⟨707, 1⟩]⟩]
def actionKeyCodes21 : List Nat := [1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1354, 1356, 1358, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1378, 1380, 1382, 1384, 1386, 1388, 1390, 1392, 1393, 1394, 1395, 1396, 1398, 1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407]
def recoveryCode21 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 0, 4, 0, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 10, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 6, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 10, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 5, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 0, 9, 0, 1, 2, 1, 2, 16, 0, 1, 0, 2, 1, 2, 16, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 0, 10, 0, 1, 2, 1, 2, 16, 0, 1, 0, 2, 1, 2, 16, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 0, 16, 0, 0, 10, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 1, 8, 0, 1, 2, 1, 2, 17, 0, 1, 0, 2, 1, 2, 17, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 8, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 2, 1, 9, 0, 1, 2, 1, 2, 17, 0, 1, 0, 2, 1, 2, 17, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 2, 1, 17, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 9, 0, 1, 2, 1, 3, 77, 0, 0, 0, 2, 1, 3, 77, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 10, 0, 1, 2, 1, 3, 77, 0, 0, 0, 2, 1, 3, 77, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 77, 0, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 8, 0, 1, 2, 1, 3, 78, 0, 0, 0, 2, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 3, 0, 9, 0, 1, 2, 1, 3, 78, 0, 0, 0, 2, 1, 3, 78, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 1, 3, 0, 78, 0, 0, 9, 0, 0, 1, 0])]
theorem block21_length : states21.length=32 := by decide
theorem block21_fields : states21.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields21 := by decide
theorem block21_codes : fields21.map mixedCode=nativeCodes21 := by decide
theorem block21_state_codes :
    states21.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes21 := by decide
theorem block21_native_codes_chain : nativeCodes21.IsChain (fun a b=>a<b) := by decide
theorem block21_faults : states21.all (fun s=>decide (s.fault=none))=true := by decide
theorem block21_bounds : states21.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block21_actions_length : actionRows21.length=50 := by decide
theorem block21_actions_ok : actionRows21.all (rowOK 944)=true := by decide
theorem block21_actions_expected :
    actionRows21.map (fun r=>(r.state,r.move))=expectedKeysAt 672 states21 := by decide
theorem block21_action_codes :
    actionRows21.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes21 := by decide
theorem block21_action_codes_chain : actionKeyCodes21.IsChain (fun a b=>a<b) := by decide
theorem block21_recovery : fields21.map recoveryRow=recoveryCode21 := by decide
theorem block21_recovery_decodes :
    recoveryCode21.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
