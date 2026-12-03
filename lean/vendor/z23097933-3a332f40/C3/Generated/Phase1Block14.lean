import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states14 : List C2.Live := [
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨13, 1, 0, 1⟩, fault := none }]
def fields14 : List (List Nat) := [
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0],
  [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0]]
def nativeCodes14 : List Nat := [15576223746327, 15576223747215, 15576223748103, 15576223748991, 15576430240959, 15576430241847, 15576430242735, 15576430243623, 15576637918296, 15576637919184, 15576637920072, 15576637920960, 15576637979568, 15576637980456, 15576637981344, 15576637982232, 15576844412928, 15576844413816, 15576844414704, 15576844415592, 15576844474200, 15576844475088, 15576844475976, 15576844476864, 16750828565616, 16750828566504, 16750828567392, 16750828568280, 16750828569168, 16750828570056, 16750828570944, 16750828575939]
def actionRows14 : List Row := [
  ⟨448, .serve, 1, [⟨456, 1⟩]⟩,
  ⟨448, .wait, 1, [⟨452, 1⟩]⟩,
  ⟨449, .serve, 1, [⟨457, 1⟩]⟩,
  ⟨449, .wait, 1, [⟨453, 1⟩]⟩,
  ⟨450, .serve, 1, [⟨458, 1⟩]⟩,
  ⟨450, .wait, 1, [⟨454, 1⟩]⟩,
  ⟨451, .serve, 1, [⟨459, 1⟩]⟩,
  ⟨451, .wait, 1, [⟨455, 1⟩]⟩,
  ⟨452, .serve, 1, [⟨460, 1⟩]⟩,
  ⟨453, .serve, 1, [⟨461, 1⟩]⟩,
  ⟨454, .serve, 1, [⟨462, 1⟩]⟩,
  ⟨455, .serve, 1, [⟨463, 1⟩]⟩,
  ⟨456, .serve, 1, [⟨222, 1⟩]⟩,
  ⟨456, .wait, 1, [⟨464, 1⟩]⟩,
  ⟨457, .serve, 1, [⟨223, 1⟩]⟩,
  ⟨457, .wait, 1, [⟨465, 1⟩]⟩,
  ⟨458, .serve, 1, [⟨224, 1⟩]⟩,
  ⟨458, .wait, 1, [⟨466, 1⟩]⟩,
  ⟨459, .serve, 1, [⟨225, 1⟩]⟩,
  ⟨459, .wait, 1, [⟨467, 1⟩]⟩,
  ⟨460, .serve, 1, [⟨221, 1⟩]⟩,
  ⟨460, .wait, 1, [⟨468, 1⟩]⟩,
  ⟨461, .serve, 1, [⟨222, 1⟩]⟩,
  ⟨461, .wait, 1, [⟨469, 1⟩]⟩,
  ⟨462, .serve, 1, [⟨223, 1⟩]⟩,
  ⟨462, .wait, 1, [⟨470, 1⟩]⟩,
  ⟨463, .serve, 1, [⟨224, 1⟩]⟩,
  ⟨463, .wait, 1, [⟨471, 1⟩]⟩,
  ⟨464, .serve, 1, [⟨221, 1⟩]⟩,
  ⟨465, .serve, 1, [⟨222, 1⟩]⟩,
  ⟨466, .serve, 1, [⟨223, 1⟩]⟩,
  ⟨467, .serve, 1, [⟨224, 1⟩]⟩,
  ⟨468, .serve, 1, [⟨220, 1⟩]⟩,
  ⟨469, .serve, 1, [⟨221, 1⟩]⟩,
  ⟨470, .serve, 1, [⟨222, 1⟩]⟩,
  ⟨471, .serve, 1, [⟨223, 1⟩]⟩,
  ⟨472, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨472, .wait, 1, [⟨480, 1⟩]⟩,
  ⟨473, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨473, .wait, 1, [⟨481, 1⟩]⟩,
  ⟨474, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨474, .wait, 1, [⟨482, 1⟩]⟩,
  ⟨475, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨475, .wait, 1, [⟨483, 1⟩]⟩,
  ⟨476, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨476, .wait, 1, [⟨484, 1⟩]⟩,
  ⟨477, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨477, .wait, 1, [⟨485, 1⟩]⟩,
  ⟨478, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨478, .wait, 1, [⟨486, 1⟩]⟩,
  ⟨479, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨479, .wait, 1, [⟨487, 1⟩]⟩]
def actionKeyCodes14 : List Nat := [896, 897, 898, 899, 900, 901, 902, 903, 904, 906, 908, 910, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 930, 932, 934, 936, 938, 940, 942, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959]
def recoveryCode14 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 1, 4, 0, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 10, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 6, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 4, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 10, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 37, 0, 0, 0, 1, 0, 1, 5, 37, 0, 0, 0, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 37, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 38, 0, 0, 0, 1, 0, 1, 5, 38, 0, 0, 0, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 38, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 5, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 4, 1, 5, 0, 39, 0, 0, 0, 1, 0, 1, 5, 39, 0, 0, 0, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0], [4, 4, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 39, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 0, 13, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1, 0])]
theorem block14_length : states14.length=32 := by decide
theorem block14_fields : states14.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields14 := by decide
theorem block14_codes : fields14.map mixedCode=nativeCodes14 := by decide
theorem block14_state_codes :
    states14.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes14 := by decide
theorem block14_native_codes_chain : nativeCodes14.IsChain (fun a b=>a<b) := by decide
theorem block14_faults : states14.all (fun s=>decide (s.fault=none))=true := by decide
theorem block14_bounds : states14.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block14_actions_length : actionRows14.length=52 := by decide
theorem block14_actions_ok : actionRows14.all (rowOK 944)=true := by decide
theorem block14_actions_expected :
    actionRows14.map (fun r=>(r.state,r.move))=expectedKeysAt 448 states14 := by decide
theorem block14_action_codes :
    actionRows14.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes14 := by decide
theorem block14_action_codes_chain : actionKeyCodes14.IsChain (fun a b=>a<b) := by decide
theorem block14_recovery : fields14.map recoveryRow=recoveryCode14 := by decide
theorem block14_recovery_decodes :
    recoveryCode14.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
