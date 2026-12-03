import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states07 : List C2.Live := [
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 2, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := some 1, tag := true, phase := .commit, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none }]
def fields07 : List (List Nat) := [
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0]]
def nativeCodes07 : List Nat := [12467336350944, 12467336351832, 12467542779864, 12467542780752, 12467542781640, 12467542782528, 12467542783416, 12467542784304, 13700569304967, 13700569305855, 13700569306743, 13700569307631, 13700775799599, 13700775800487, 13700775801375, 13700775802263, 13700983476936, 13700983477824, 13700983478712, 13700983479600, 13700983538208, 13700983539096, 13700983539984, 13700983540872, 13701189971568, 13701189972456, 13701189973344, 13701189974232, 13701190032840, 13701190033728, 13701190034616, 13701190035504]
def actionRows07 : List Row := [
  ⟨224, .serve, 1, [⟨179, 1⟩]⟩,
  ⟨224, .wait, 1, [⟨230, 1⟩]⟩,
  ⟨225, .serve, 1, [⟨180, 1⟩]⟩,
  ⟨225, .wait, 1, [⟨231, 1⟩]⟩,
  ⟨226, .serve, 1, [⟨174, 1⟩]⟩,
  ⟨227, .serve, 1, [⟨175, 1⟩]⟩,
  ⟨228, .serve, 1, [⟨176, 1⟩]⟩,
  ⟨229, .serve, 1, [⟨177, 1⟩]⟩,
  ⟨230, .serve, 1, [⟨178, 1⟩]⟩,
  ⟨231, .serve, 1, [⟨179, 1⟩]⟩,
  ⟨232, .serve, 1, [⟨240, 1⟩]⟩,
  ⟨232, .wait, 1, [⟨236, 1⟩]⟩,
  ⟨233, .serve, 1, [⟨241, 1⟩]⟩,
  ⟨233, .wait, 1, [⟨237, 1⟩]⟩,
  ⟨234, .serve, 1, [⟨242, 1⟩]⟩,
  ⟨234, .wait, 1, [⟨238, 1⟩]⟩,
  ⟨235, .serve, 1, [⟨243, 1⟩]⟩,
  ⟨235, .wait, 1, [⟨239, 1⟩]⟩,
  ⟨236, .serve, 1, [⟨244, 1⟩]⟩,
  ⟨237, .serve, 1, [⟨245, 1⟩]⟩,
  ⟨238, .serve, 1, [⟨246, 1⟩]⟩,
  ⟨239, .serve, 1, [⟨247, 1⟩]⟩,
  ⟨240, .serve, 1, [⟨36, 1⟩]⟩,
  ⟨240, .wait, 1, [⟨248, 1⟩]⟩,
  ⟨241, .serve, 1, [⟨37, 1⟩]⟩,
  ⟨241, .wait, 1, [⟨249, 1⟩]⟩,
  ⟨242, .serve, 1, [⟨38, 1⟩]⟩,
  ⟨242, .wait, 1, [⟨250, 1⟩]⟩,
  ⟨243, .serve, 1, [⟨39, 1⟩]⟩,
  ⟨243, .wait, 1, [⟨251, 1⟩]⟩,
  ⟨244, .serve, 1, [⟨35, 1⟩]⟩,
  ⟨244, .wait, 1, [⟨252, 1⟩]⟩,
  ⟨245, .serve, 1, [⟨36, 1⟩]⟩,
  ⟨245, .wait, 1, [⟨253, 1⟩]⟩,
  ⟨246, .serve, 1, [⟨37, 1⟩]⟩,
  ⟨246, .wait, 1, [⟨254, 1⟩]⟩,
  ⟨247, .serve, 1, [⟨38, 1⟩]⟩,
  ⟨247, .wait, 1, [⟨255, 1⟩]⟩,
  ⟨248, .serve, 1, [⟨35, 1⟩]⟩,
  ⟨249, .serve, 1, [⟨36, 1⟩]⟩,
  ⟨250, .serve, 1, [⟨37, 1⟩]⟩,
  ⟨251, .serve, 1, [⟨38, 1⟩]⟩,
  ⟨252, .serve, 1, [⟨34, 1⟩]⟩,
  ⟨253, .serve, 1, [⟨35, 1⟩]⟩,
  ⟨254, .serve, 1, [⟨36, 1⟩]⟩,
  ⟨255, .serve, 1, [⟨37, 1⟩]⟩]
def actionKeyCodes07 : List Nat := [448, 449, 450, 451, 452, 454, 456, 458, 460, 462, 464, 465, 466, 467, 468, 469, 470, 471, 472, 474, 476, 478, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 498, 500, 502, 504, 506, 508, 510]
def recoveryCode07 : List C3.Boundary.Table.Row := [
  ([3, 0, 2, 1, 2, 1, 6, 0, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 0, 9, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 3, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 4, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 5, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 6, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 7, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([3, 0, 2, 1, 2, 1, 6, 1, 8, 0, 1, 1, 1, 6, 0, 0, 0, 0, 4, 1, 6, 0, 0, 0, 0, 0, 1, 2, 1, 6, 0, 0, 0, 0, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0], [3, 4, 1, 1, 0, 2, 1, 2, 1, 6, 1, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 10, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 6, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 10, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 5, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 1, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0])]
theorem block07_length : states07.length=32 := by decide
theorem block07_fields : states07.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields07 := by decide
theorem block07_codes : fields07.map mixedCode=nativeCodes07 := by decide
theorem block07_state_codes :
    states07.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes07 := by decide
theorem block07_native_codes_chain : nativeCodes07.IsChain (fun a b=>a<b) := by decide
theorem block07_faults : states07.all (fun s=>decide (s.fault=none))=true := by decide
theorem block07_bounds : states07.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block07_actions_length : actionRows07.length=46 := by decide
theorem block07_actions_ok : actionRows07.all (rowOK 944)=true := by decide
theorem block07_actions_expected :
    actionRows07.map (fun r=>(r.state,r.move))=expectedKeysAt 224 states07 := by decide
theorem block07_action_codes :
    actionRows07.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes07 := by decide
theorem block07_action_codes_chain : actionKeyCodes07.IsChain (fun a b=>a<b) := by decide
theorem block07_recovery : fields07.map recoveryRow=recoveryCode07 := by decide
theorem block07_recovery_decodes :
    recoveryCode07.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
