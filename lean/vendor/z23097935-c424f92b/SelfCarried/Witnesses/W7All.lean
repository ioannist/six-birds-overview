import SelfCarried.Witnesses.W7

namespace SelfCarried.W7.Three

def L23M (M : Nat) : Fin 3 → Nat := fun | 0 => 2 | 1 => 3 | _ => M

def h23M (M : Nat) (hM : 1 ≤ M) : ∀ c, 1 ≤ L23M M c := by
  intro c
  fin_cases c <;> simp [L23M] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M15_finite_obstruction :
    viable (L23M 15) (h23M 15 (by decide)) target moves 17 = ∅ := by decide

theorem W7_M15_not_self_carried :
    ¬ (scheduler (L23M 15) (h23M 15 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 17
    moves_complete W7_M15_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M1_finite_obstruction :
    viable (L23M 1) (h23M 1 (by decide)) target moves 2 = ∅ := by decide

theorem W7_M1_not_self_carried :
    ¬ (scheduler (L23M 1) (h23M 1 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 2
    moves_complete W7_M1_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M2_finite_obstruction :
    viable (L23M 2) (h23M 2 (by decide)) target moves 3 = ∅ := by decide

theorem W7_M2_not_self_carried :
    ¬ (scheduler (L23M 2) (h23M 2 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 3
    moves_complete W7_M2_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M3_finite_obstruction :
    viable (L23M 3) (h23M 3 (by decide)) target moves 4 = ∅ := by decide

theorem W7_M3_not_self_carried :
    ¬ (scheduler (L23M 3) (h23M 3 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 4
    moves_complete W7_M3_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M4_finite_obstruction :
    viable (L23M 4) (h23M 4 (by decide)) target moves 6 = ∅ := by decide

theorem W7_M4_not_self_carried :
    ¬ (scheduler (L23M 4) (h23M 4 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 6
    moves_complete W7_M4_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M5_finite_obstruction :
    viable (L23M 5) (h23M 5 (by decide)) target moves 6 = ∅ := by decide

theorem W7_M5_not_self_carried :
    ¬ (scheduler (L23M 5) (h23M 5 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 6
    moves_complete W7_M5_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M6_finite_obstruction :
    viable (L23M 6) (h23M 6 (by decide)) target moves 8 = ∅ := by decide

theorem W7_M6_not_self_carried :
    ¬ (scheduler (L23M 6) (h23M 6 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 8
    moves_complete W7_M6_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M7_finite_obstruction :
    viable (L23M 7) (h23M 7 (by decide)) target moves 9 = ∅ := by
  exact W7_1_finite_obstruction

theorem W7_M7_not_self_carried :
    ¬ (scheduler (L23M 7) (h23M 7 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 9
    moves_complete W7_M7_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M8_finite_obstruction :
    viable (L23M 8) (h23M 8 (by decide)) target moves 10 = ∅ := by decide

theorem W7_M8_not_self_carried :
    ¬ (scheduler (L23M 8) (h23M 8 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 10
    moves_complete W7_M8_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M9_finite_obstruction :
    viable (L23M 9) (h23M 9 (by decide)) target moves 11 = ∅ := by decide

theorem W7_M9_not_self_carried :
    ¬ (scheduler (L23M 9) (h23M 9 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 11
    moves_complete W7_M9_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M10_finite_obstruction :
    viable (L23M 10) (h23M 10 (by decide)) target moves 12 = ∅ := by decide

theorem W7_M10_not_self_carried :
    ¬ (scheduler (L23M 10) (h23M 10 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 12
    moves_complete W7_M10_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M11_finite_obstruction :
    viable (L23M 11) (h23M 11 (by decide)) target moves 13 = ∅ := by decide

theorem W7_M11_not_self_carried :
    ¬ (scheduler (L23M 11) (h23M 11 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 13
    moves_complete W7_M11_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M12_finite_obstruction :
    viable (L23M 12) (h23M 12 (by decide)) target moves 14 = ∅ := by decide

theorem W7_M12_not_self_carried :
    ¬ (scheduler (L23M 12) (h23M 12 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 14
    moves_complete W7_M12_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M13_finite_obstruction :
    viable (L23M 13) (h23M 13 (by decide)) target moves 15 = ∅ := by decide

theorem W7_M13_not_self_carried :
    ¬ (scheduler (L23M 13) (h23M 13 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 15
    moves_complete W7_M13_finite_obstruction

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem W7_M14_finite_obstruction :
    viable (L23M 14) (h23M 14 (by decide)) target moves 16 = ∅ := by decide

theorem W7_M14_not_self_carried :
    ¬ (scheduler (L23M 14) (h23M 14 (by decide))).SelfCarried target target :=
  no_self_carriage_of_viable_empty _ _ target target moves 16
    moves_complete W7_M14_finite_obstruction

end SelfCarried.W7.Three
