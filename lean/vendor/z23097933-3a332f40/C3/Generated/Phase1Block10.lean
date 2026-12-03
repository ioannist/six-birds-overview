import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states10 : List C2.Live := [
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 1, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 1, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none }]
def fields10 : List (List Nat) := [
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0]]
def nativeCodes10 : List Nat := [14328334830048, 14328334830936, 14328334831824, 14328334832712, 14328334891320, 14328334892208, 14328334893096, 14328334893984, 14948318735427, 14948318736315, 14948527716459, 14948527717347, 14948785121463, 14948785122351, 14948787669135, 14948787670023, 14948994102495, 14948994103383, 14948996650167, 14948996651055, 14949078887847, 14949078888735, 14949078889623, 14949078890511, 14949285382479, 14949285383367, 14949285384255, 14949285385143, 14949493059816, 14949493060704, 14949493061592, 14949493062480]
def actionRows10 : List Row := [
  ⟨320, .serve, 1, [⟨105, 1⟩]⟩,
  ⟨321, .serve, 1, [⟨106, 1⟩]⟩,
  ⟨322, .serve, 1, [⟨107, 1⟩]⟩,
  ⟨323, .serve, 1, [⟨108, 1⟩]⟩,
  ⟨324, .serve, 1, [⟨104, 1⟩]⟩,
  ⟨325, .serve, 1, [⟨105, 1⟩]⟩,
  ⟨326, .serve, 1, [⟨106, 1⟩]⟩,
  ⟨327, .serve, 1, [⟨107, 1⟩]⟩,
  ⟨328, .serve, 1, [⟨332, 1⟩]⟩,
  ⟨328, .wait, 1, [⟨330, 1⟩]⟩,
  ⟨329, .serve, 1, [⟨333, 1⟩]⟩,
  ⟨329, .wait, 1, [⟨331, 1⟩]⟩,
  ⟨330, .serve, 1, [⟨334, 1⟩]⟩,
  ⟨331, .serve, 1, [⟨335, 1⟩]⟩,
  ⟨332, .serve, 4, [⟨282, 3⟩, ⟨414, 1⟩]⟩,
  ⟨332, .wait, 1, [⟨336, 1⟩]⟩,
  ⟨333, .serve, 4, [⟨283, 3⟩, ⟨415, 1⟩]⟩,
  ⟨333, .wait, 1, [⟨337, 1⟩]⟩,
  ⟨334, .serve, 4, [⟨281, 3⟩, ⟨413, 1⟩]⟩,
  ⟨334, .wait, 1, [⟨338, 1⟩]⟩,
  ⟨335, .serve, 4, [⟨282, 3⟩, ⟨414, 1⟩]⟩,
  ⟨335, .wait, 1, [⟨339, 1⟩]⟩,
  ⟨336, .serve, 4, [⟨281, 3⟩, ⟨413, 1⟩]⟩,
  ⟨337, .serve, 4, [⟨282, 3⟩, ⟨414, 1⟩]⟩,
  ⟨338, .serve, 4, [⟨280, 3⟩, ⟨412, 1⟩]⟩,
  ⟨339, .serve, 4, [⟨281, 3⟩, ⟨413, 1⟩]⟩,
  ⟨340, .serve, 1, [⟨348, 1⟩]⟩,
  ⟨340, .wait, 1, [⟨344, 1⟩]⟩,
  ⟨341, .serve, 1, [⟨349, 1⟩]⟩,
  ⟨341, .wait, 1, [⟨345, 1⟩]⟩,
  ⟨342, .serve, 1, [⟨350, 1⟩]⟩,
  ⟨342, .wait, 1, [⟨346, 1⟩]⟩,
  ⟨343, .serve, 1, [⟨351, 1⟩]⟩,
  ⟨343, .wait, 1, [⟨347, 1⟩]⟩,
  ⟨344, .serve, 1, [⟨352, 1⟩]⟩,
  ⟨345, .serve, 1, [⟨353, 1⟩]⟩,
  ⟨346, .serve, 1, [⟨354, 1⟩]⟩,
  ⟨347, .serve, 1, [⟨355, 1⟩]⟩,
  ⟨348, .serve, 1, [⟨152, 1⟩]⟩,
  ⟨348, .wait, 1, [⟨356, 1⟩]⟩,
  ⟨349, .serve, 1, [⟨153, 1⟩]⟩,
  ⟨349, .wait, 1, [⟨357, 1⟩]⟩,
  ⟨350, .serve, 1, [⟨154, 1⟩]⟩,
  ⟨350, .wait, 1, [⟨358, 1⟩]⟩,
  ⟨351, .serve, 1, [⟨155, 1⟩]⟩,
  ⟨351, .wait, 1, [⟨359, 1⟩]⟩]
def actionKeyCodes10 : List Nat := [640, 642, 644, 646, 648, 650, 652, 654, 656, 657, 658, 659, 660, 662, 664, 665, 666, 667, 668, 669, 670, 671, 672, 674, 676, 678, 680, 681, 682, 683, 684, 685, 686, 687, 688, 690, 692, 694, 696, 697, 698, 699, 700, 701, 702, 703]
def recoveryCode10 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 5, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 0, 9, 0, 1, 1, 0, 2, 26, 0, 1, 0, 3, 0, 2, 26, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 0, 10, 0, 1, 1, 0, 2, 26, 0, 1, 0, 3, 0, 2, 26, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 1, 8, 0, 1, 1, 0, 2, 27, 0, 1, 0, 3, 0, 2, 27, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 1, 9, 0, 1, 1, 0, 2, 27, 0, 1, 0, 3, 0, 2, 27, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 9, 0, 1, 1, 0, 3, 47, 0, 0, 0, 3, 0, 3, 47, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 10, 0, 1, 1, 0, 3, 47, 0, 0, 0, 3, 0, 3, 47, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 8, 0, 1, 1, 0, 3, 48, 0, 0, 0, 3, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 9, 0, 1, 1, 0, 3, 48, 0, 0, 0, 3, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 8, 0, 1, 1, 0, 3, 48, 0, 0, 0, 3, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 9, 0, 1, 1, 0, 3, 48, 0, 0, 0, 3, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 7, 0, 1, 1, 0, 3, 49, 0, 0, 0, 3, 0, 3, 49, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 8, 0, 1, 1, 0, 3, 49, 0, 0, 0, 3, 0, 3, 49, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 10, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 6, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 3, 0, 4, 0, 12, 0, 0, 0, 1, 0, 0, 4, 12, 0, 1, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 12, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 10, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 32, 0, 0, 0, 1, 0, 0, 5, 32, 0, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 32, 0, 10, 0, 0, 0, 0])]
theorem block10_length : states10.length=32 := by decide
theorem block10_fields : states10.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields10 := by decide
theorem block10_codes : fields10.map mixedCode=nativeCodes10 := by decide
theorem block10_state_codes :
    states10.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes10 := by decide
theorem block10_native_codes_chain : nativeCodes10.IsChain (fun a b=>a<b) := by decide
theorem block10_faults : states10.all (fun s=>decide (s.fault=none))=true := by decide
theorem block10_bounds : states10.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block10_actions_length : actionRows10.length=46 := by decide
theorem block10_actions_ok : actionRows10.all (rowOK 944)=true := by decide
theorem block10_actions_expected :
    actionRows10.map (fun r=>(r.state,r.move))=expectedKeysAt 320 states10 := by decide
theorem block10_action_codes :
    actionRows10.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes10 := by decide
theorem block10_action_codes_chain : actionKeyCodes10.IsChain (fun a b=>a<b) := by decide
theorem block10_recovery : fields10.map recoveryRow=recoveryCode10 := by decide
theorem block10_recovery_decodes :
    recoveryCode10.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
