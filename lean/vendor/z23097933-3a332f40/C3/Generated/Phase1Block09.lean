import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states09 : List C2.Live := [
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := false, phase := .ack, gap := true, outgoing := none, incoming := some ⟨true, 0, false, 3⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := false, outgoing := none, incoming := some ⟨false, 0, true, 0⟩, used := .empty, stocks := ⟨10, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨6, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .backward, gap := true, outgoing := none, incoming := some ⟨false, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 1⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 1⟩, used := .empty, stocks := ⟨10, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 3, plant := some 1, forward := some 0, backward := some 0, last := some 1, requested := some 0, pending := none, tag := true, phase := .ack, gap := false, outgoing := none, incoming := some ⟨true, 0, true, 2⟩, used := .empty, stocks := ⟨9, 0, 0, 0⟩, fault := none }]
def fields09 : List (List Nat) := [
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0],
  [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0]]
def nativeCodes09 : List Nat := [14325237957576, 14325237958464, 14325237959352, 14325237960240, 14325238018848, 14325238019736, 14325238020624, 14325238021512, 14325444452208, 14325444453096, 14325444453984, 14325444454872, 14325444513480, 14325444514368, 14325444515256, 14325444516144, 14327714163447, 14327714164335, 14327714165223, 14327714166111, 14327920658079, 14327920658967, 14327920659855, 14327920660743, 14328128335416, 14328128336304, 14328128337192, 14328128338080, 14328128396688, 14328128397576, 14328128398464, 14328128399352]
def actionRows09 : List Row := [
  ⟨288, .serve, 1, [⟨94, 1⟩]⟩,
  ⟨288, .wait, 1, [⟨296, 1⟩]⟩,
  ⟨289, .serve, 1, [⟨95, 1⟩]⟩,
  ⟨289, .wait, 1, [⟨297, 1⟩]⟩,
  ⟨290, .serve, 1, [⟨96, 1⟩]⟩,
  ⟨290, .wait, 1, [⟨298, 1⟩]⟩,
  ⟨291, .serve, 1, [⟨97, 1⟩]⟩,
  ⟨291, .wait, 1, [⟨299, 1⟩]⟩,
  ⟨292, .serve, 1, [⟨93, 1⟩]⟩,
  ⟨292, .wait, 1, [⟨300, 1⟩]⟩,
  ⟨293, .serve, 1, [⟨94, 1⟩]⟩,
  ⟨293, .wait, 1, [⟨301, 1⟩]⟩,
  ⟨294, .serve, 1, [⟨95, 1⟩]⟩,
  ⟨294, .wait, 1, [⟨302, 1⟩]⟩,
  ⟨295, .serve, 1, [⟨96, 1⟩]⟩,
  ⟨295, .wait, 1, [⟨303, 1⟩]⟩,
  ⟨296, .serve, 1, [⟨93, 1⟩]⟩,
  ⟨297, .serve, 1, [⟨94, 1⟩]⟩,
  ⟨298, .serve, 1, [⟨95, 1⟩]⟩,
  ⟨299, .serve, 1, [⟨96, 1⟩]⟩,
  ⟨300, .serve, 1, [⟨92, 1⟩]⟩,
  ⟨301, .serve, 1, [⟨93, 1⟩]⟩,
  ⟨302, .serve, 1, [⟨94, 1⟩]⟩,
  ⟨303, .serve, 1, [⟨95, 1⟩]⟩,
  ⟨304, .serve, 1, [⟨312, 1⟩]⟩,
  ⟨304, .wait, 1, [⟨308, 1⟩]⟩,
  ⟨305, .serve, 1, [⟨313, 1⟩]⟩,
  ⟨305, .wait, 1, [⟨309, 1⟩]⟩,
  ⟨306, .serve, 1, [⟨314, 1⟩]⟩,
  ⟨306, .wait, 1, [⟨310, 1⟩]⟩,
  ⟨307, .serve, 1, [⟨315, 1⟩]⟩,
  ⟨307, .wait, 1, [⟨311, 1⟩]⟩,
  ⟨308, .serve, 1, [⟨316, 1⟩]⟩,
  ⟨309, .serve, 1, [⟨317, 1⟩]⟩,
  ⟨310, .serve, 1, [⟨318, 1⟩]⟩,
  ⟨311, .serve, 1, [⟨319, 1⟩]⟩,
  ⟨312, .serve, 1, [⟨106, 1⟩]⟩,
  ⟨312, .wait, 1, [⟨320, 1⟩]⟩,
  ⟨313, .serve, 1, [⟨107, 1⟩]⟩,
  ⟨313, .wait, 1, [⟨321, 1⟩]⟩,
  ⟨314, .serve, 1, [⟨108, 1⟩]⟩,
  ⟨314, .wait, 1, [⟨322, 1⟩]⟩,
  ⟨315, .serve, 1, [⟨109, 1⟩]⟩,
  ⟨315, .wait, 1, [⟨323, 1⟩]⟩,
  ⟨316, .serve, 1, [⟨105, 1⟩]⟩,
  ⟨316, .wait, 1, [⟨324, 1⟩]⟩,
  ⟨317, .serve, 1, [⟨106, 1⟩]⟩,
  ⟨317, .wait, 1, [⟨325, 1⟩]⟩,
  ⟨318, .serve, 1, [⟨107, 1⟩]⟩,
  ⟨318, .wait, 1, [⟨326, 1⟩]⟩,
  ⟨319, .serve, 1, [⟨108, 1⟩]⟩,
  ⟨319, .wait, 1, [⟨327, 1⟩]⟩]
def actionKeyCodes09 : List Nat := [576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 594, 596, 598, 600, 602, 604, 606, 608, 609, 610, 611, 612, 613, 614, 615, 616, 618, 620, 622, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]
def recoveryCode09 : List C3.Boundary.Table.Row := [
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 10, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 22, 0, 0, 0, 1, 0, 0, 5, 22, 0, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 22, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 0, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 0, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 9, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 23, 0, 0, 0, 1, 0, 0, 5, 23, 0, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 23, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 5, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 5, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 6, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 7, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 0, 5, 1, 8, 0, 1, 1, 0, 5, 0, 0, 0, 0, 2, 0, 5, 0, 24, 0, 0, 0, 1, 0, 0, 5, 24, 0, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 0, 5, 1, 0, 24, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 0, 10, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 6, 0, 0, 0, 1, 0, 1, 4, 6, 0, 1, 0, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 0, 0, 6, 0, 10, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 6, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 6, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 7, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 7, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 8, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 8, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 4, 1, 9, 0, 1, 1, 1, 4, 0, 0, 0, 0, 2, 1, 4, 0, 7, 0, 0, 0, 1, 0, 1, 4, 7, 0, 1, 0, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 4, 1, 0, 7, 0, 9, 0, 0, 1, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 9, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 10, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 27, 0, 0, 0, 1, 0, 1, 5, 27, 0, 0, 0, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 27, 0, 10, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 6, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 6, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 7, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 7, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 8, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 8, 0, 0, 0, 0]),
  ([4, 0, 2, 1, 0, 1, 5, 0, 9, 0, 1, 1, 1, 5, 0, 0, 0, 0, 2, 1, 5, 0, 28, 0, 0, 0, 1, 0, 1, 5, 28, 0, 0, 0, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0], [4, 2, 1, 1, 0, 2, 1, 0, 1, 5, 0, 0, 28, 0, 9, 0, 0, 0, 0])]
theorem block09_length : states09.length=32 := by decide
theorem block09_fields : states09.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields09 := by decide
theorem block09_codes : fields09.map mixedCode=nativeCodes09 := by decide
theorem block09_state_codes :
    states09.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes09 := by decide
theorem block09_native_codes_chain : nativeCodes09.IsChain (fun a b=>a<b) := by decide
theorem block09_faults : states09.all (fun s=>decide (s.fault=none))=true := by decide
theorem block09_bounds : states09.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block09_actions_length : actionRows09.length=52 := by decide
theorem block09_actions_ok : actionRows09.all (rowOK 944)=true := by decide
theorem block09_actions_expected :
    actionRows09.map (fun r=>(r.state,r.move))=expectedKeysAt 288 states09 := by decide
theorem block09_action_codes :
    actionRows09.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes09 := by decide
theorem block09_action_codes_chain : actionKeyCodes09.IsChain (fun a b=>a<b) := by decide
theorem block09_recovery : fields09.map recoveryRow=recoveryCode09 := by decide
theorem block09_recovery_decodes :
    recoveryCode09.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
