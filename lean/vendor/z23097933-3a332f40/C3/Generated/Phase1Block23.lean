import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states23 : List C2.Live := [
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none }]
def fields23 : List (List Nat) := [
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0]]
def nativeCodes23 : List Nat := [21157149384399, 21157149385287, 21157149386175, 21157149387063, 21157357061736, 21157357062624, 21157357063512, 21157357064400, 21157357123008, 21157357123896, 21157357124784, 21157357125672, 21157563556368, 21157563557256, 21157563558144, 21157563559032, 21157563617640, 21157563618528, 21157563619416, 21157563620304, 21159833267607, 21159833268495, 21159833269383, 21159833270271, 21160039762239, 21160039763127, 21160039764015, 21160039764903, 21160247439576, 21160247440464, 21160247441352, 21160247442240]
def actionRows23 : List Row := [
  ⟨736, .serve, 1, [⟨744, 1⟩]⟩,
  ⟨737, .serve, 1, [⟨745, 1⟩]⟩,
  ⟨738, .serve, 1, [⟨746, 1⟩]⟩,
  ⟨739, .serve, 1, [⟨747, 1⟩]⟩,
  ⟨740, .serve, 1, [⟨830, 1⟩]⟩,
  ⟨740, .wait, 1, [⟨748, 1⟩]⟩,
  ⟨741, .serve, 1, [⟨831, 1⟩]⟩,
  ⟨741, .wait, 1, [⟨749, 1⟩]⟩,
  ⟨742, .serve, 1, [⟨832, 1⟩]⟩,
  ⟨742, .wait, 1, [⟨750, 1⟩]⟩,
  ⟨743, .serve, 1, [⟨833, 1⟩]⟩,
  ⟨743, .wait, 1, [⟨751, 1⟩]⟩,
  ⟨744, .serve, 1, [⟨829, 1⟩]⟩,
  ⟨744, .wait, 1, [⟨752, 1⟩]⟩,
  ⟨745, .serve, 1, [⟨830, 1⟩]⟩,
  ⟨745, .wait, 1, [⟨753, 1⟩]⟩,
  ⟨746, .serve, 1, [⟨831, 1⟩]⟩,
  ⟨746, .wait, 1, [⟨754, 1⟩]⟩,
  ⟨747, .serve, 1, [⟨832, 1⟩]⟩,
  ⟨747, .wait, 1, [⟨755, 1⟩]⟩,
  ⟨748, .serve, 1, [⟨829, 1⟩]⟩,
  ⟨749, .serve, 1, [⟨830, 1⟩]⟩,
  ⟨750, .serve, 1, [⟨831, 1⟩]⟩,
  ⟨751, .serve, 1, [⟨832, 1⟩]⟩,
  ⟨752, .serve, 1, [⟨828, 1⟩]⟩,
  ⟨753, .serve, 1, [⟨829, 1⟩]⟩,
  ⟨754, .serve, 1, [⟨830, 1⟩]⟩,
  ⟨755, .serve, 1, [⟨831, 1⟩]⟩,
  ⟨756, .serve, 1, [⟨764, 1⟩]⟩,
  ⟨756, .wait, 1, [⟨760, 1⟩]⟩,
  ⟨757, .serve, 1, [⟨765, 1⟩]⟩,
  ⟨757, .wait, 1, [⟨761, 1⟩]⟩,
  ⟨758, .serve, 1, [⟨766, 1⟩]⟩,
  ⟨758, .wait, 1, [⟨762, 1⟩]⟩,
  ⟨759, .serve, 1, [⟨767, 1⟩]⟩,
  ⟨759, .wait, 1, [⟨763, 1⟩]⟩,
  ⟨760, .serve, 1, [⟨768, 1⟩]⟩,
  ⟨761, .serve, 1, [⟨769, 1⟩]⟩,
  ⟨762, .serve, 1, [⟨770, 1⟩]⟩,
  ⟨763, .serve, 1, [⟨771, 1⟩]⟩,
  ⟨764, .serve, 1, [⟨842, 1⟩]⟩,
  ⟨764, .wait, 1, [⟨772, 1⟩]⟩,
  ⟨765, .serve, 1, [⟨843, 1⟩]⟩,
  ⟨765, .wait, 1, [⟨773, 1⟩]⟩,
  ⟨766, .serve, 1, [⟨844, 1⟩]⟩,
  ⟨766, .wait, 1, [⟨774, 1⟩]⟩,
  ⟨767, .serve, 1, [⟨845, 1⟩]⟩,
  ⟨767, .wait, 1, [⟨775, 1⟩]⟩]
def actionKeyCodes23 : List Nat := [1472, 1474, 1476, 1478, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1498, 1500, 1502, 1504, 1506, 1508, 1510, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1522, 1524, 1526, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535]
def recoveryCode23 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 0, 4, 1, 6, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 10, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 5, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 0, 10, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 6, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 7, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 8, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 4, 1, 9, 0, 1, 2, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 10, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0])]
theorem block23_length : states23.length=32 := by decide
theorem block23_fields : states23.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields23 := by decide
theorem block23_codes : fields23.map mixedCode=nativeCodes23 := by decide
theorem block23_state_codes :
    states23.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes23 := by decide
theorem block23_native_codes_chain : nativeCodes23.IsChain (fun a b=>a<b) := by decide
theorem block23_faults : states23.all (fun s=>decide (s.fault=none))=true := by decide
theorem block23_bounds : states23.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block23_actions_length : actionRows23.length=48 := by decide
theorem block23_actions_ok : actionRows23.all (rowOK 944)=true := by decide
theorem block23_actions_expected :
    actionRows23.map (fun r=>(r.state,r.move))=expectedKeysAt 736 states23 := by decide
theorem block23_action_codes :
    actionRows23.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes23 := by decide
theorem block23_action_codes_chain : actionKeyCodes23.IsChain (fun a b=>a<b) := by decide
theorem block23_recovery : fields23.map recoveryRow=recoveryCode23 := by decide
theorem block23_recovery_decodes :
    recoveryCode23.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
