import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states12 : List C2.Live := [
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 1, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := false, outgoing := some ⟨false, 1, false, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .forward, gap := true, outgoing := some ⟨false, 1, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := false, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .plant, gap := true, outgoing := some ⟨true, 0, false, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none }]
def fields12 : List (List Nat) := [
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0]]
def nativeCodes12 : List Nat := [14952383437656, 14952383438544, 14952383439432, 14952383440320, 14952383498928, 14952383499816, 14952383500704, 14952383501592, 14952589932288, 14952589933176, 14952589934064, 14952589934952, 14952589993560, 14952589994448, 14952589995336, 14952589996224, 15572573216067, 15572573216955, 15572782197099, 15572782197987, 15573039602103, 15573039602991, 15573042149775, 15573042150663, 15573248583135, 15573248584023, 15573251130807, 15573251131695, 15573333368487, 15573333369375, 15573333370263, 15573333371151]
def actionRows12 : List Row := [
  ⟨384, .serve, 1, [⟨164, 1⟩]⟩,
  ⟨384, .wait, 1, [⟨392, 1⟩]⟩,
  ⟨385, .serve, 1, [⟨165, 1⟩]⟩,
  ⟨385, .wait, 1, [⟨393, 1⟩]⟩,
  ⟨386, .serve, 1, [⟨166, 1⟩]⟩,
  ⟨386, .wait, 1, [⟨394, 1⟩]⟩,
  ⟨387, .serve, 1, [⟨167, 1⟩]⟩,
  ⟨387, .wait, 1, [⟨395, 1⟩]⟩,
  ⟨388, .serve, 1, [⟨163, 1⟩]⟩,
  ⟨388, .wait, 1, [⟨396, 1⟩]⟩,
  ⟨389, .serve, 1, [⟨164, 1⟩]⟩,
  ⟨389, .wait, 1, [⟨397, 1⟩]⟩,
  ⟨390, .serve, 1, [⟨165, 1⟩]⟩,
  ⟨390, .wait, 1, [⟨398, 1⟩]⟩,
  ⟨391, .serve, 1, [⟨166, 1⟩]⟩,
  ⟨391, .wait, 1, [⟨399, 1⟩]⟩,
  ⟨392, .serve, 1, [⟨163, 1⟩]⟩,
  ⟨393, .serve, 1, [⟨164, 1⟩]⟩,
  ⟨394, .serve, 1, [⟨165, 1⟩]⟩,
  ⟨395, .serve, 1, [⟨166, 1⟩]⟩,
  ⟨396, .serve, 1, [⟨162, 1⟩]⟩,
  ⟨397, .serve, 1, [⟨163, 1⟩]⟩,
  ⟨398, .serve, 1, [⟨164, 1⟩]⟩,
  ⟨399, .serve, 1, [⟨165, 1⟩]⟩,
  ⟨400, .serve, 1, [⟨404, 1⟩]⟩,
  ⟨400, .wait, 1, [⟨402, 1⟩]⟩,
  ⟨401, .serve, 1, [⟨405, 1⟩]⟩,
  ⟨401, .wait, 1, [⟨403, 1⟩]⟩,
  ⟨402, .serve, 1, [⟨406, 1⟩]⟩,
  ⟨403, .serve, 1, [⟨407, 1⟩]⟩,
  ⟨404, .serve, 2, [⟨234, 1⟩, ⟨342, 1⟩]⟩,
  ⟨404, .wait, 1, [⟨408, 1⟩]⟩,
  ⟨405, .serve, 2, [⟨235, 1⟩, ⟨343, 1⟩]⟩,
  ⟨405, .wait, 1, [⟨409, 1⟩]⟩,
  ⟨406, .serve, 2, [⟨233, 1⟩, ⟨341, 1⟩]⟩,
  ⟨406, .wait, 1, [⟨410, 1⟩]⟩,
  ⟨407, .serve, 2, [⟨234, 1⟩, ⟨342, 1⟩]⟩,
  ⟨407, .wait, 1, [⟨411, 1⟩]⟩,
  ⟨408, .serve, 2, [⟨233, 1⟩, ⟨341, 1⟩]⟩,
  ⟨409, .serve, 2, [⟨234, 1⟩, ⟨342, 1⟩]⟩,
  ⟨410, .serve, 2, [⟨232, 1⟩, ⟨340, 1⟩]⟩,
  ⟨411, .serve, 2, [⟨233, 1⟩, ⟨341, 1⟩]⟩,
  ⟨412, .serve, 1, [⟨420, 1⟩]⟩,
  ⟨412, .wait, 1, [⟨416, 1⟩]⟩,
  ⟨413, .serve, 1, [⟨421, 1⟩]⟩,
  ⟨413, .wait, 1, [⟨417, 1⟩]⟩,
  ⟨414, .serve, 1, [⟨422, 1⟩]⟩,
  ⟨414, .wait, 1, [⟨418, 1⟩]⟩,
  ⟨415, .serve, 1, [⟨423, 1⟩]⟩,
  ⟨415, .wait, 1, [⟨419, 1⟩]⟩]
def actionKeyCodes12 : List Nat := [768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 786, 788, 790, 792, 794, 796, 798, 800, 801, 802, 803, 804, 806, 808, 809, 810, 811, 812, 813, 814, 815, 816, 818, 820, 822, 824, 825, 826, 827, 828, 829, 830, 831]
def recoveryCode12 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 10, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 5, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 3, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 0, 9, 0, 1, 1, 0, 2, 26, 0, 1, 0, 4, 0, 2, 26, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 0, 10, 0, 1, 1, 0, 2, 26, 0, 1, 0, 4, 0, 2, 26, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 0, 26, 0, 0, 10, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 1, 8, 0, 1, 1, 0, 2, 27, 0, 1, 0, 4, 0, 2, 27, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 8, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 2, 1, 9, 0, 1, 1, 0, 2, 27, 0, 1, 0, 4, 0, 2, 27, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 2, 1, 27, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 9, 0, 1, 1, 0, 3, 47, 0, 0, 0, 4, 0, 3, 47, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 10, 0, 1, 1, 0, 3, 47, 0, 0, 0, 4, 0, 3, 47, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 47, 0, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 8, 0, 1, 1, 0, 3, 48, 0, 0, 0, 4, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 0, 9, 0, 1, 1, 0, 3, 48, 0, 0, 0, 4, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 0, 48, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 8, 0, 1, 1, 0, 3, 48, 0, 0, 0, 4, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 9, 0, 1, 1, 0, 3, 48, 0, 0, 0, 4, 0, 3, 48, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 48, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 7, 0, 1, 1, 0, 3, 49, 0, 0, 0, 4, 0, 3, 49, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 3, 1, 8, 0, 1, 1, 0, 3, 49, 0, 0, 0, 4, 0, 3, 49, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 3, 1, 49, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 10, 0, 1, 1, 0, 4, 0, 0, 0, 0, 4, 0, 4, 0, 11, 0, 0, 0, 1, 0, 0, 4, 11, 0, 1, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 11, 0, 10, 0, 0, 1, 0])]
theorem block12_length : states12.length=32 := by decide
theorem block12_fields : states12.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields12 := by decide
theorem block12_codes : fields12.map mixedCode=nativeCodes12 := by decide
theorem block12_state_codes :
    states12.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes12 := by decide
theorem block12_native_codes_chain : nativeCodes12.IsChain (fun a b=>a<b) := by decide
theorem block12_faults : states12.all (fun s=>decide (s.fault=none))=true := by decide
theorem block12_bounds : states12.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block12_actions_length : actionRows12.length=50 := by decide
theorem block12_actions_ok : actionRows12.all (rowOK 944)=true := by decide
theorem block12_actions_expected :
    actionRows12.map (fun r=>(r.state,r.move))=expectedKeysAt 384 states12 := by decide
theorem block12_action_codes :
    actionRows12.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes12 := by decide
theorem block12_action_codes_chain : actionKeyCodes12.IsChain (fun a b=>a<b) := by decide
theorem block12_recovery : fields12.map recoveryRow=recoveryCode12 := by decide
theorem block12_recovery_decodes :
    recoveryCode12.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
