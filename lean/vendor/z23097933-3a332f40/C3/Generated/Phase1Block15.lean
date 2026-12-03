import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states15 : List C2.Live := [
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := false, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 4, plant := some 0, forward := some 0, backward := some 0, last := some 0, requested := some 1, pending := some 0, tag := false, phase := .commit, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none }]
def fields15 : List (List Nat) := [
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [5, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0]]
def nativeCodes15 : List Nat := [16751034998088, 16751034998976, 16751034999864, 16751035000752, 16751035001640, 16751035002528, 16751035003416, 16751035008411, 16751241441771, 16751447874243, 16753718632656, 16753718633544, 16753718634432, 16753718635320, 16753718636208, 16753718637096, 16753718637984, 16753925065128, 16753925066016, 16753925066904, 16753925067792, 16753925068680, 16753925069568, 16753925070456, 16754131508811, 16754337941283, 16793766706272, 16793766707160, 16793766708048, 16793766708936, 16793766709824, 16793766710712]
def actionRows15 : List Row := [
  ⟨480, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨481, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨482, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨483, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨484, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨485, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨486, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨487, .serve, 1, [⟨488, 1⟩]⟩,
  ⟨488, .serve, 1, [⟨589, 1⟩]⟩,
  ⟨488, .wait, 1, [⟨489, 1⟩]⟩,
  ⟨489, .serve, 1, [⟨588, 1⟩]⟩,
  ⟨490, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨490, .wait, 1, [⟨497, 1⟩]⟩,
  ⟨491, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨491, .wait, 1, [⟨498, 1⟩]⟩,
  ⟨492, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨492, .wait, 1, [⟨499, 1⟩]⟩,
  ⟨493, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨493, .wait, 1, [⟨500, 1⟩]⟩,
  ⟨494, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨494, .wait, 1, [⟨501, 1⟩]⟩,
  ⟨495, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨495, .wait, 1, [⟨502, 1⟩]⟩,
  ⟨496, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨496, .wait, 1, [⟨503, 1⟩]⟩,
  ⟨497, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨498, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨499, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨500, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨501, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨502, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨503, .serve, 1, [⟨504, 1⟩]⟩,
  ⟨504, .serve, 1, [⟨625, 1⟩]⟩,
  ⟨504, .wait, 1, [⟨505, 1⟩]⟩,
  ⟨505, .serve, 1, [⟨624, 1⟩]⟩,
  ⟨506, .serve, 1, [⟨491, 1⟩]⟩,
  ⟨506, .wait, 1, [⟨512, 1⟩]⟩,
  ⟨507, .serve, 1, [⟨492, 1⟩]⟩,
  ⟨507, .wait, 1, [⟨513, 1⟩]⟩,
  ⟨508, .serve, 1, [⟨493, 1⟩]⟩,
  ⟨508, .wait, 1, [⟨514, 1⟩]⟩,
  ⟨509, .serve, 1, [⟨494, 1⟩]⟩,
  ⟨509, .wait, 1, [⟨515, 1⟩]⟩,
  ⟨510, .serve, 1, [⟨495, 1⟩]⟩,
  ⟨510, .wait, 1, [⟨516, 1⟩]⟩,
  ⟨511, .serve, 1, [⟨496, 1⟩]⟩,
  ⟨511, .wait, 1, [⟨517, 1⟩]⟩]
def actionKeyCodes15 : List Nat := [960, 962, 964, 966, 968, 970, 972, 974, 976, 977, 978, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 996, 998, 1000, 1002, 1004, 1006, 1008, 1009, 1010, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023]
def recoveryCode15 : List C3.Boundary.Table.Row := [
  ([5, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 0, 1, 1, 11, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([5, 0, 1, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [5, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 4, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 5, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 6, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 7, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 8, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([5, 0, 1, 2, 1, 0, 6, 0, 9, 0, 1, 2, 0, 6, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0], [5, 1, 1, 1, 0, 1, 2, 1, 0, 6, 0, 0, 0, 0, 9, 0, 0, 0, 0])]
theorem block15_length : states15.length=32 := by decide
theorem block15_fields : states15.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields15 := by decide
theorem block15_codes : fields15.map mixedCode=nativeCodes15 := by decide
theorem block15_state_codes :
    states15.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes15 := by decide
theorem block15_native_codes_chain : nativeCodes15.IsChain (fun a b=>a<b) := by decide
theorem block15_faults : states15.all (fun s=>decide (s.fault=none))=true := by decide
theorem block15_bounds : states15.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block15_actions_length : actionRows15.length=47 := by decide
theorem block15_actions_ok : actionRows15.all (rowOK 944)=true := by decide
theorem block15_actions_expected :
    actionRows15.map (fun r=>(r.state,r.move))=expectedKeysAt 480 states15 := by decide
theorem block15_action_codes :
    actionRows15.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes15 := by decide
theorem block15_action_codes_chain : actionKeyCodes15.IsChain (fun a b=>a<b) := by decide
theorem block15_recovery : fields15.map recoveryRow=recoveryCode15 := by decide
theorem block15_recovery_decodes :
    recoveryCode15.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
