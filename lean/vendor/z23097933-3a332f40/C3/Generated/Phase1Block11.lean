import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states11 : List C2.Live := [
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 1, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 1, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .forward, gap := false, outgoing := some ⟨false, 1, true, true, 0⟩, incoming := none, used := .empty, stocks := ⟨10, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨8, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .forward, gap := true, outgoing := some ⟨false, 1, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 1, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 0, true, true, 1⟩, incoming := none, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 0, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := false, outgoing := some ⟨true, 0, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 0, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 0, true, true, 2⟩, incoming := none, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 0, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .plant, gap := true, outgoing := some ⟨true, 0, true, true, 3⟩, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 1, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 2, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 1, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none }]
def fields11 : List (List Nat) := [
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 0, 36, 0, 0, 9, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 0, 36, 0, 0, 10, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 1, 37, 0, 0, 8, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 1, 37, 0, 0, 9, 1, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 57, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 57, 0, 0, 10, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 58, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 58, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 58, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 58, 0, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 59, 0, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 59, 0, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0],
  [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0]]
def nativeCodes11 : List Nat := [14949493121088, 14949493121976, 14949493122864, 14949493123752, 14949699554448, 14949699555336, 14949699556224, 14949699557112, 14949699615720, 14949699616608, 14949699617496, 14949699618384, 14951234288067, 14951234288955, 14951443269099, 14951443269987, 14951700674103, 14951700674991, 14951703221775, 14951703222663, 14951909655135, 14951909656023, 14951912202807, 14951912203695, 14951969265687, 14951969266575, 14951969267463, 14951969268351, 14952175760319, 14952175761207, 14952175762095, 14952175762983]
def actionRows11 : List Row := [
  ⟨352, .serve, 1, [⟨151, 1⟩]⟩,
  ⟨352, .wait, 1, [⟨360, 1⟩]⟩,
  ⟨353, .serve, 1, [⟨152, 1⟩]⟩,
  ⟨353, .wait, 1, [⟨361, 1⟩]⟩,
  ⟨354, .serve, 1, [⟨153, 1⟩]⟩,
  ⟨354, .wait, 1, [⟨362, 1⟩]⟩,
  ⟨355, .serve, 1, [⟨154, 1⟩]⟩,
  ⟨355, .wait, 1, [⟨363, 1⟩]⟩,
  ⟨356, .serve, 1, [⟨151, 1⟩]⟩,
  ⟨357, .serve, 1, [⟨152, 1⟩]⟩,
  ⟨358, .serve, 1, [⟨153, 1⟩]⟩,
  ⟨359, .serve, 1, [⟨154, 1⟩]⟩,
  ⟨360, .serve, 1, [⟨150, 1⟩]⟩,
  ⟨361, .serve, 1, [⟨151, 1⟩]⟩,
  ⟨362, .serve, 1, [⟨152, 1⟩]⟩,
  ⟨363, .serve, 1, [⟨153, 1⟩]⟩,
  ⟨364, .serve, 1, [⟨368, 1⟩]⟩,
  ⟨364, .wait, 1, [⟨366, 1⟩]⟩,
  ⟨365, .serve, 1, [⟨369, 1⟩]⟩,
  ⟨365, .wait, 1, [⟨367, 1⟩]⟩,
  ⟨366, .serve, 1, [⟨370, 1⟩]⟩,
  ⟨367, .serve, 1, [⟨371, 1⟩]⟩,
  ⟨368, .serve, 4, [⟨306, 3⟩, ⟨450, 1⟩]⟩,
  ⟨368, .wait, 1, [⟨372, 1⟩]⟩,
  ⟨369, .serve, 4, [⟨307, 3⟩, ⟨451, 1⟩]⟩,
  ⟨369, .wait, 1, [⟨373, 1⟩]⟩,
  ⟨370, .serve, 4, [⟨305, 3⟩, ⟨449, 1⟩]⟩,
  ⟨370, .wait, 1, [⟨374, 1⟩]⟩,
  ⟨371, .serve, 4, [⟨306, 3⟩, ⟨450, 1⟩]⟩,
  ⟨371, .wait, 1, [⟨375, 1⟩]⟩,
  ⟨372, .serve, 4, [⟨305, 3⟩, ⟨449, 1⟩]⟩,
  ⟨373, .serve, 4, [⟨306, 3⟩, ⟨450, 1⟩]⟩,
  ⟨374, .serve, 4, [⟨304, 3⟩, ⟨448, 1⟩]⟩,
  ⟨375, .serve, 4, [⟨305, 3⟩, ⟨449, 1⟩]⟩,
  ⟨376, .serve, 1, [⟨384, 1⟩]⟩,
  ⟨376, .wait, 1, [⟨380, 1⟩]⟩,
  ⟨377, .serve, 1, [⟨385, 1⟩]⟩,
  ⟨377, .wait, 1, [⟨381, 1⟩]⟩,
  ⟨378, .serve, 1, [⟨386, 1⟩]⟩,
  ⟨378, .wait, 1, [⟨382, 1⟩]⟩,
  ⟨379, .serve, 1, [⟨387, 1⟩]⟩,
  ⟨379, .wait, 1, [⟨383, 1⟩]⟩,
  ⟨380, .serve, 1, [⟨388, 1⟩]⟩,
  ⟨381, .serve, 1, [⟨389, 1⟩]⟩,
  ⟨382, .serve, 1, [⟨390, 1⟩]⟩,
  ⟨383, .serve, 1, [⟨391, 1⟩]⟩]
def actionKeyCodes11 : List Nat := [704, 705, 706, 707, 708, 709, 710, 711, 712, 714, 716, 718, 720, 722, 724, 726, 728, 729, 730, 731, 732, 734, 736, 737, 738, 739, 740, 741, 742, 743, 744, 746, 748, 750, 752, 753, 754, 755, 756, 757, 758, 759, 760, 762, 764, 766]
def recoveryCode11 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 0, 5, 0, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 33, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 33, 0, 0, 0, 1, 0, 0, 5, 33, 0, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 33, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 5, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 3, 0, 5, 0, 34, 0, 0, 0, 1, 0, 0, 5, 34, 0, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0], [4, 3, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 34, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 2, 0, 9, 0, 1, 1, 1, 2, 36, 0, 1, 0, 3, 1, 2, 36, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 36, 0, 0, 9, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 0, 36, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 2, 0, 10, 0, 1, 1, 1, 2, 36, 0, 1, 0, 3, 1, 2, 36, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 0, 36, 0, 0, 10, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 0, 36, 0, 0, 10, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 2, 1, 8, 0, 1, 1, 1, 2, 37, 0, 1, 0, 3, 1, 2, 37, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 37, 0, 0, 8, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 1, 37, 0, 0, 8, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 2, 1, 9, 0, 1, 1, 1, 2, 37, 0, 1, 0, 3, 1, 2, 37, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 37, 0, 0, 9, 1, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 2, 1, 37, 0, 0, 9, 1, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 0, 9, 0, 1, 1, 1, 3, 57, 0, 0, 0, 3, 1, 3, 57, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 57, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 57, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 0, 10, 0, 1, 1, 1, 3, 57, 0, 0, 0, 3, 1, 3, 57, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 57, 0, 0, 10, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 57, 0, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 0, 8, 0, 1, 1, 1, 3, 58, 0, 0, 0, 3, 1, 3, 58, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 58, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 58, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 0, 9, 0, 1, 1, 1, 3, 58, 0, 0, 0, 3, 1, 3, 58, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 0, 58, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 0, 58, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 1, 8, 0, 1, 1, 1, 3, 58, 0, 0, 0, 3, 1, 3, 58, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 58, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 58, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 1, 9, 0, 1, 1, 1, 3, 58, 0, 0, 0, 3, 1, 3, 58, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 58, 0, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 58, 0, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 1, 7, 0, 1, 1, 1, 3, 59, 0, 0, 0, 3, 1, 3, 59, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 59, 0, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 59, 0, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 3, 1, 8, 0, 1, 1, 1, 3, 59, 0, 0, 0, 3, 1, 3, 59, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 3, 1, 59, 0, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 3, 1, 59, 0, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 10, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 16, 0, 0, 0, 1, 0, 1, 4, 16, 0, 1, 0, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 16, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 6, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 3, 1, 4, 0, 17, 0, 0, 0, 1, 0, 1, 4, 17, 0, 1, 0, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0], [4, 3, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 17, 0, 9, 0, 0, 1, 0])]
theorem block11_length : states11.length=32 := by decide
theorem block11_fields : states11.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields11 := by decide
theorem block11_codes : fields11.map mixedCode=nativeCodes11 := by decide
theorem block11_state_codes :
    states11.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes11 := by decide
theorem block11_native_codes_chain : nativeCodes11.IsChain (fun a b=>a<b) := by decide
theorem block11_faults : states11.all (fun s=>decide (s.fault=none))=true := by decide
theorem block11_bounds : states11.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block11_actions_length : actionRows11.length=46 := by decide
theorem block11_actions_ok : actionRows11.all (rowOK 944)=true := by decide
theorem block11_actions_expected :
    actionRows11.map (fun r=>(r.state,r.move))=expectedKeysAt 352 states11 := by decide
theorem block11_action_codes :
    actionRows11.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes11 := by decide
theorem block11_action_codes_chain : actionKeyCodes11.IsChain (fun a b=>a<b) := by decide
theorem block11_recovery : fields11.map recoveryRow=recoveryCode11 := by decide
theorem block11_recovery_decodes :
    recoveryCode11.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
