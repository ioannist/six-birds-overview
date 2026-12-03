import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states24 : List C2.Live := [
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 2, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 5, plant := some 3, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none }]
def fields24 : List (List Nat) := [
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0],
  [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0],
  [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0]]
def nativeCodes24 : List Nat := [21160247500848, 21160247501736, 21160247502624, 21160247503512, 21160453934208, 21160453935096, 21160453935984, 21160453936872, 21160453995480, 21160453996368, 21160453997256, 21160453998144, 21781197370407, 21781197371295, 21781197372183, 21781197373071, 21781403865039, 21781403865927, 21781403866815, 21781403867703, 21781611542376, 21781611543264, 21781611544152, 21781611545040, 21781611603648, 21781611604536, 21781611605424, 21781611606312, 21781818037008, 21781818037896, 21781818038784, 21781818039672]
def actionRows24 : List Row := [
  ⟨768, .serve, 1, [⟨841, 1⟩]⟩,
  ⟨768, .wait, 1, [⟨776, 1⟩]⟩,
  ⟨769, .serve, 1, [⟨842, 1⟩]⟩,
  ⟨769, .wait, 1, [⟨777, 1⟩]⟩,
  ⟨770, .serve, 1, [⟨843, 1⟩]⟩,
  ⟨770, .wait, 1, [⟨778, 1⟩]⟩,
  ⟨771, .serve, 1, [⟨844, 1⟩]⟩,
  ⟨771, .wait, 1, [⟨779, 1⟩]⟩,
  ⟨772, .serve, 1, [⟨841, 1⟩]⟩,
  ⟨773, .serve, 1, [⟨842, 1⟩]⟩,
  ⟨774, .serve, 1, [⟨843, 1⟩]⟩,
  ⟨775, .serve, 1, [⟨844, 1⟩]⟩,
  ⟨776, .serve, 1, [⟨840, 1⟩]⟩,
  ⟨777, .serve, 1, [⟨841, 1⟩]⟩,
  ⟨778, .serve, 1, [⟨842, 1⟩]⟩,
  ⟨779, .serve, 1, [⟨843, 1⟩]⟩,
  ⟨780, .serve, 1, [⟨788, 1⟩]⟩,
  ⟨780, .wait, 1, [⟨784, 1⟩]⟩,
  ⟨781, .serve, 1, [⟨789, 1⟩]⟩,
  ⟨781, .wait, 1, [⟨785, 1⟩]⟩,
  ⟨782, .serve, 1, [⟨790, 1⟩]⟩,
  ⟨782, .wait, 1, [⟨786, 1⟩]⟩,
  ⟨783, .serve, 1, [⟨791, 1⟩]⟩,
  ⟨783, .wait, 1, [⟨787, 1⟩]⟩,
  ⟨784, .serve, 1, [⟨792, 1⟩]⟩,
  ⟨785, .serve, 1, [⟨793, 1⟩]⟩,
  ⟨786, .serve, 1, [⟨794, 1⟩]⟩,
  ⟨787, .serve, 1, [⟨795, 1⟩]⟩,
  ⟨788, .serve, 1, [⟨888, 1⟩]⟩,
  ⟨788, .wait, 1, [⟨796, 1⟩]⟩,
  ⟨789, .serve, 1, [⟨889, 1⟩]⟩,
  ⟨789, .wait, 1, [⟨797, 1⟩]⟩,
  ⟨790, .serve, 1, [⟨890, 1⟩]⟩,
  ⟨790, .wait, 1, [⟨798, 1⟩]⟩,
  ⟨791, .serve, 1, [⟨891, 1⟩]⟩,
  ⟨791, .wait, 1, [⟨799, 1⟩]⟩,
  ⟨792, .serve, 1, [⟨887, 1⟩]⟩,
  ⟨792, .wait, 1, [⟨800, 1⟩]⟩,
  ⟨793, .serve, 1, [⟨888, 1⟩]⟩,
  ⟨793, .wait, 1, [⟨801, 1⟩]⟩,
  ⟨794, .serve, 1, [⟨889, 1⟩]⟩,
  ⟨794, .wait, 1, [⟨802, 1⟩]⟩,
  ⟨795, .serve, 1, [⟨890, 1⟩]⟩,
  ⟨795, .wait, 1, [⟨803, 1⟩]⟩,
  ⟨796, .serve, 1, [⟨887, 1⟩]⟩,
  ⟨797, .serve, 1, [⟨888, 1⟩]⟩,
  ⟨798, .serve, 1, [⟨889, 1⟩]⟩,
  ⟨799, .serve, 1, [⟨890, 1⟩]⟩]
def actionKeyCodes24 : List Nat := [1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1546, 1548, 1550, 1552, 1554, 1556, 1558, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1570, 1572, 1574, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1594, 1596, 1598]
def recoveryCode24 : List C3.Boundary.Table.Row := [
  ([6, 0, 1, 2, 0, 1, 5, 0, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 0, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 9, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 5, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 6, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 7, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 1, 5, 1, 8, 0, 1, 2, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0], [6, 3, 1, 1, 0, 1, 2, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 0, 10, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 6, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 7, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 8, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 4, 1, 9, 0, 1, 2, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 10, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 0, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 6, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 7, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 8, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([6, 0, 1, 2, 0, 0, 5, 1, 9, 0, 1, 2, 0, 5, 0, 0, 0, 0, 4, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0], [6, 4, 1, 1, 0, 1, 2, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0])]
theorem block24_length : states24.length=32 := by decide
theorem block24_fields : states24.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields24 := by decide
theorem block24_codes : fields24.map mixedCode=nativeCodes24 := by decide
theorem block24_state_codes :
    states24.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes24 := by decide
theorem block24_native_codes_chain : nativeCodes24.IsChain (fun a b=>a<b) := by decide
theorem block24_faults : states24.all (fun s=>decide (s.fault=none))=true := by decide
theorem block24_bounds : states24.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block24_actions_length : actionRows24.length=48 := by decide
theorem block24_actions_ok : actionRows24.all (rowOK 944)=true := by decide
theorem block24_actions_expected :
    actionRows24.map (fun r=>(r.state,r.move))=expectedKeysAt 768 states24 := by decide
theorem block24_action_codes :
    actionRows24.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes24 := by decide
theorem block24_action_codes_chain : actionKeyCodes24.IsChain (fun a b=>a<b) := by decide
theorem block24_recovery : fields24.map recoveryRow=recoveryCode24 := by decide
theorem block24_recovery_decodes :
    recoveryCode24.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
