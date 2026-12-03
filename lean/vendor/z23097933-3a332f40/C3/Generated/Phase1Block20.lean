import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states20 : List C2.Live := [
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 0, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 0, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 1, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 1, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none }]
def fields20 : List (List Nat) := [
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0],
  [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0],
  [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0]]
def nativeCodes20 : List Nat := [19911530179359, 19911530180247, 19911530181135, 19911530182023, 19911737856696, 19911737857584, 19911737858472, 19911737859360, 19911737917968, 19911737918856, 19911737919744, 19911737920632, 19911944351328, 19911944352216, 19911944353104, 19911944353992, 19911944412600, 19911944413488, 19911944414376, 19911944415264, 20531877285507, 20531877286395, 20532086266539, 20532086267427, 20532445613943, 20532445614831, 20532448161615, 20532448162503, 20532654594975, 20532654595863, 20532657142647, 20532657143535]
def actionRows20 : List Row := [
  ⟨640, .serve, 1, [⟨648, 1⟩]⟩,
  ⟨641, .serve, 1, [⟨649, 1⟩]⟩,
  ⟨642, .serve, 1, [⟨650, 1⟩]⟩,
  ⟨643, .serve, 1, [⟨651, 1⟩]⟩,
  ⟨644, .serve, 1, [⟨520, 1⟩]⟩,
  ⟨644, .wait, 1, [⟨652, 1⟩]⟩,
  ⟨645, .serve, 1, [⟨521, 1⟩]⟩,
  ⟨645, .wait, 1, [⟨653, 1⟩]⟩,
  ⟨646, .serve, 1, [⟨522, 1⟩]⟩,
  ⟨646, .wait, 1, [⟨654, 1⟩]⟩,
  ⟨647, .serve, 1, [⟨523, 1⟩]⟩,
  ⟨647, .wait, 1, [⟨655, 1⟩]⟩,
  ⟨648, .serve, 1, [⟨519, 1⟩]⟩,
  ⟨648, .wait, 1, [⟨656, 1⟩]⟩,
  ⟨649, .serve, 1, [⟨520, 1⟩]⟩,
  ⟨649, .wait, 1, [⟨657, 1⟩]⟩,
  ⟨650, .serve, 1, [⟨521, 1⟩]⟩,
  ⟨650, .wait, 1, [⟨658, 1⟩]⟩,
  ⟨651, .serve, 1, [⟨522, 1⟩]⟩,
  ⟨651, .wait, 1, [⟨659, 1⟩]⟩,
  ⟨652, .serve, 1, [⟨519, 1⟩]⟩,
  ⟨653, .serve, 1, [⟨520, 1⟩]⟩,
  ⟨654, .serve, 1, [⟨521, 1⟩]⟩,
  ⟨655, .serve, 1, [⟨522, 1⟩]⟩,
  ⟨656, .serve, 1, [⟨518, 1⟩]⟩,
  ⟨657, .serve, 1, [⟨519, 1⟩]⟩,
  ⟨658, .serve, 1, [⟨520, 1⟩]⟩,
  ⟨659, .serve, 1, [⟨521, 1⟩]⟩,
  ⟨660, .serve, 1, [⟨664, 1⟩]⟩,
  ⟨660, .wait, 1, [⟨662, 1⟩]⟩,
  ⟨661, .serve, 1, [⟨665, 1⟩]⟩,
  ⟨661, .wait, 1, [⟨663, 1⟩]⟩,
  ⟨662, .serve, 1, [⟨666, 1⟩]⟩,
  ⟨663, .serve, 1, [⟨667, 1⟩]⟩,
  ⟨664, .serve, 2, [⟨602, 1⟩, ⟨734, 1⟩]⟩,
  ⟨664, .wait, 1, [⟨668, 1⟩]⟩,
  ⟨665, .serve, 2, [⟨603, 1⟩, ⟨735, 1⟩]⟩,
  ⟨665, .wait, 1, [⟨669, 1⟩]⟩,
  ⟨666, .serve, 2, [⟨601, 1⟩, ⟨733, 1⟩]⟩,
  ⟨666, .wait, 1, [⟨670, 1⟩]⟩,
  ⟨667, .serve, 2, [⟨602, 1⟩, ⟨734, 1⟩]⟩,
  ⟨667, .wait, 1, [⟨671, 1⟩]⟩,
  ⟨668, .serve, 2, [⟨601, 1⟩, ⟨733, 1⟩]⟩,
  ⟨669, .serve, 2, [⟨602, 1⟩, ⟨734, 1⟩]⟩,
  ⟨670, .serve, 2, [⟨600, 1⟩, ⟨732, 1⟩]⟩,
  ⟨671, .serve, 2, [⟨601, 1⟩, ⟨733, 1⟩]⟩]
def actionKeyCodes20 : List Nat := [1280, 1282, 1284, 1286, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1306, 1308, 1310, 1312, 1314, 1316, 1318, 1320, 1321, 1322, 1323, 1324, 1326, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1338, 1340, 1342]
def recoveryCode20 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 1, 4, 1, 6, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 10, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 5, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0], [6, 1, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 0, 9, 0, 1, 2, 0, 2, 6, 0, 1, 0, 2, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 0, 10, 0, 1, 2, 0, 2, 6, 0, 1, 0, 2, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 6, 0, 0, 10, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 1, 8, 0, 1, 2, 0, 2, 7, 0, 1, 0, 2, 0, 2, 7, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 8, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 2, 1, 9, 0, 1, 2, 0, 2, 7, 0, 1, 0, 2, 0, 2, 7, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 2, 1, 7, 0, 0, 9, 1, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 9, 0, 1, 2, 0, 3, 67, 0, 0, 0, 2, 0, 3, 67, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 10, 0, 1, 2, 0, 3, 67, 0, 0, 0, 2, 0, 3, 67, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 67, 0, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 8, 0, 1, 2, 0, 3, 68, 0, 0, 0, 2, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 0, 9, 0, 1, 2, 0, 3, 68, 0, 0, 0, 2, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 0, 68, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 8, 0, 1, 2, 0, 3, 68, 0, 0, 0, 2, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 9, 0, 1, 2, 0, 3, 68, 0, 0, 0, 2, 0, 3, 68, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 68, 0, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 7, 0, 1, 2, 0, 3, 69, 0, 0, 0, 2, 0, 3, 69, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 3, 1, 8, 0, 1, 2, 0, 3, 69, 0, 0, 0, 2, 0, 3, 69, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0], [6, 2, 1, 1, 0, 1, 2, 0, 0, 3, 1, 69, 0, 0, 8, 0, 0, 1, 0])]
theorem block20_length : states20.length=32 := by decide
theorem block20_fields : states20.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields20 := by decide
theorem block20_codes : fields20.map mixedCode=nativeCodes20 := by decide
theorem block20_state_codes :
    states20.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes20 := by decide
theorem block20_native_codes_chain : nativeCodes20.IsChain (fun a b=>a<b) := by decide
theorem block20_faults : states20.all (fun s=>decide (s.fault=none))=true := by decide
theorem block20_bounds : states20.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block20_actions_length : actionRows20.length=46 := by decide
theorem block20_actions_ok : actionRows20.all (rowOK 944)=true := by decide
theorem block20_actions_expected :
    actionRows20.map (fun r=>(r.state,r.move))=expectedKeysAt 640 states20 := by decide
theorem block20_action_codes :
    actionRows20.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes20 := by decide
theorem block20_action_codes_chain : actionKeyCodes20.IsChain (fun a b=>a<b) := by decide
theorem block20_recovery : fields20.map recoveryRow=recoveryCode20 := by decide
theorem block20_recovery_decodes :
    recoveryCode20.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
