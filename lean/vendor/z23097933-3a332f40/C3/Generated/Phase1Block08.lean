import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states08 : List C2.Live := [
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 0, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, true, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, false, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none }]
def fields08 : List (List Nat) := [
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0],
  [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0]]
def nativeCodes08 : List Nat := [13703459682807, 13703459683695, 13703459684583, 13703459685471, 13703666177439, 13703666178327, 13703666179215, 13703666180103, 13703873854776, 13703873855664, 13703873856552, 13703873857440, 13703873916048, 13703873916936, 13703873917824, 13703873918712, 13704080349408, 13704080350296, 13704080351184, 13704080352072, 13704080410680, 13704080411568, 13704080412456, 13704080413344, 14324823785607, 14324823786495, 14324823787383, 14324823788271, 14325030280239, 14325030281127, 14325030282015, 14325030282903]
def actionRows08 : List Row := [
  ⟨256, .serve, 1, [⟨264, 1⟩]⟩,
  ⟨256, .wait, 1, [⟨260, 1⟩]⟩,
  ⟨257, .serve, 1, [⟨265, 1⟩]⟩,
  ⟨257, .wait, 1, [⟨261, 1⟩]⟩,
  ⟨258, .serve, 1, [⟨266, 1⟩]⟩,
  ⟨258, .wait, 1, [⟨262, 1⟩]⟩,
  ⟨259, .serve, 1, [⟨267, 1⟩]⟩,
  ⟨259, .wait, 1, [⟨263, 1⟩]⟩,
  ⟨260, .serve, 1, [⟨268, 1⟩]⟩,
  ⟨261, .serve, 1, [⟨269, 1⟩]⟩,
  ⟨262, .serve, 1, [⟨270, 1⟩]⟩,
  ⟨263, .serve, 1, [⟨271, 1⟩]⟩,
  ⟨264, .serve, 1, [⟨48, 1⟩]⟩,
  ⟨264, .wait, 1, [⟨272, 1⟩]⟩,
  ⟨265, .serve, 1, [⟨49, 1⟩]⟩,
  ⟨265, .wait, 1, [⟨273, 1⟩]⟩,
  ⟨266, .serve, 1, [⟨50, 1⟩]⟩,
  ⟨266, .wait, 1, [⟨274, 1⟩]⟩,
  ⟨267, .serve, 1, [⟨51, 1⟩]⟩,
  ⟨267, .wait, 1, [⟨275, 1⟩]⟩,
  ⟨268, .serve, 1, [⟨47, 1⟩]⟩,
  ⟨268, .wait, 1, [⟨276, 1⟩]⟩,
  ⟨269, .serve, 1, [⟨48, 1⟩]⟩,
  ⟨269, .wait, 1, [⟨277, 1⟩]⟩,
  ⟨270, .serve, 1, [⟨49, 1⟩]⟩,
  ⟨270, .wait, 1, [⟨278, 1⟩]⟩,
  ⟨271, .serve, 1, [⟨50, 1⟩]⟩,
  ⟨271, .wait, 1, [⟨279, 1⟩]⟩,
  ⟨272, .serve, 1, [⟨47, 1⟩]⟩,
  ⟨273, .serve, 1, [⟨48, 1⟩]⟩,
  ⟨274, .serve, 1, [⟨49, 1⟩]⟩,
  ⟨275, .serve, 1, [⟨50, 1⟩]⟩,
  ⟨276, .serve, 1, [⟨46, 1⟩]⟩,
  ⟨277, .serve, 1, [⟨47, 1⟩]⟩,
  ⟨278, .serve, 1, [⟨48, 1⟩]⟩,
  ⟨279, .serve, 1, [⟨49, 1⟩]⟩,
  ⟨280, .serve, 1, [⟨288, 1⟩]⟩,
  ⟨280, .wait, 1, [⟨284, 1⟩]⟩,
  ⟨281, .serve, 1, [⟨289, 1⟩]⟩,
  ⟨281, .wait, 1, [⟨285, 1⟩]⟩,
  ⟨282, .serve, 1, [⟨290, 1⟩]⟩,
  ⟨282, .wait, 1, [⟨286, 1⟩]⟩,
  ⟨283, .serve, 1, [⟨291, 1⟩]⟩,
  ⟨283, .wait, 1, [⟨287, 1⟩]⟩,
  ⟨284, .serve, 1, [⟨292, 1⟩]⟩,
  ⟨285, .serve, 1, [⟨293, 1⟩]⟩,
  ⟨286, .serve, 1, [⟨294, 1⟩]⟩,
  ⟨287, .serve, 1, [⟨295, 1⟩]⟩]
def actionKeyCodes08 : List Nat := [512, 513, 514, 515, 516, 517, 518, 519, 520, 522, 524, 526, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 546, 548, 550, 552, 554, 556, 558, 560, 561, 562, 563, 564, 565, 566, 567, 568, 570, 572, 574]
def recoveryCode08 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 1, 4, 0, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 10, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 6, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 10, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 28, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 5, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 1, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 1, 1, 5, 0, 29, 0, 0, 0, 1, 0, 1, 5, 29, 0, 0, 0, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0], [4, 1, 1, 1, 0, 2, 1, 0, 1, 5, 1, 0, 29, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 0, 10, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 0, 0, 1, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 6, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 7, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 8, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 0, 4, 1, 9, 0, 1, 1, 0, 4, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 4, 1, 0, 2, 0, 9, 0, 0, 1, 0])]
theorem block08_length : states08.length=32 := by decide
theorem block08_fields : states08.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields08 := by decide
theorem block08_codes : fields08.map mixedCode=nativeCodes08 := by decide
theorem block08_state_codes :
    states08.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes08 := by decide
theorem block08_native_codes_chain : nativeCodes08.IsChain (fun a b=>a<b) := by decide
theorem block08_faults : states08.all (fun s=>decide (s.fault=none))=true := by decide
theorem block08_bounds : states08.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block08_actions_length : actionRows08.length=48 := by decide
theorem block08_actions_ok : actionRows08.all (rowOK 944)=true := by decide
theorem block08_actions_expected :
    actionRows08.map (fun r=>(r.state,r.move))=expectedKeysAt 256 states08 := by decide
theorem block08_action_codes :
    actionRows08.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes08 := by decide
theorem block08_action_codes_chain : actionKeyCodes08.IsChain (fun a b=>a<b) := by decide
theorem block08_recovery : fields08.map recoveryRow=recoveryCode08 := by decide
theorem block08_recovery_decodes :
    recoveryCode08.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
