import C4.Generated.Native2Core
import C4.Generated.Native2Blocks0
import C4.Generated.Native2Blocks1
import C4.Generated.Native2Blocks2
import C4.Generated.Native2Blocks3
import C4.Generated.Native2Blocks4
import C4.Generated.Native2Blocks5
import C4.Generated.Native2Blocks6
import C4.Generated.Native2Blocks7
import C4.Generated.Native2Blocks8
namespace C4.Generated.Native2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open C2
def rows : List Row := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74 ++ block75 ++ block76 ++ block77 ++ block78 ++ block79 ++ block80 ++ block81 ++ block82 ++ block83 ++ block84 ++ block85 ++ block86 ++ block87 ++ block88
def coverageRows0 : List Row := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9
def coverageRows1 : List Row := block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19
def coverageRows2 : List Row := block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29
def coverageRows3 : List Row := block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39
def coverageRows4 : List Row := block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49
def coverageRows5 : List Row := block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58
def coverageRows6 : List Row := block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68
def coverageRows7 : List Row := block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74 ++ block75 ++ block76 ++ block77 ++ block78
def coverageRows8 : List Row := block79 ++ block80 ++ block81 ++ block82 ++ block83 ++ block84 ++ block85 ++ block86
def coverageRows9 : List Row := block87 ++ block88
theorem C4_T3_native_row_count : rows.length=5664 := by decide

theorem C4_T3_coverageRows0_mem {r : Row} (h : r ∈ coverageRows0) : r ∈ rows := by
  simp [coverageRows0, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows1_mem {r : Row} (h : r ∈ coverageRows1) : r ∈ rows := by
  simp [coverageRows1, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows2_mem {r : Row} (h : r ∈ coverageRows2) : r ∈ rows := by
  simp [coverageRows2, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows3_mem {r : Row} (h : r ∈ coverageRows3) : r ∈ rows := by
  simp [coverageRows3, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows4_mem {r : Row} (h : r ∈ coverageRows4) : r ∈ rows := by
  simp [coverageRows4, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows5_mem {r : Row} (h : r ∈ coverageRows5) : r ∈ rows := by
  simp [coverageRows5, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows6_mem {r : Row} (h : r ∈ coverageRows6) : r ∈ rows := by
  simp [coverageRows6, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows7_mem {r : Row} (h : r ∈ coverageRows7) : r ∈ rows := by
  simp [coverageRows7, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows8_mem {r : Row} (h : r ∈ coverageRows8) : r ∈ rows := by
  simp [coverageRows8, rows] at h ⊢
  aesop

theorem C4_T3_coverageRows9_mem {r : Row} (h : r ∈ coverageRows9) : r ∈ rows := by
  simp [coverageRows9, rows] at h ⊢
  aesop

def Covers : Prop := ∀ i : Fin 944, ∀ m : Fin 2, ∀ t : Fin 4,
 C2.allowed (C2.schedulerView (state i)) (if m=0 then Move.serve else Move.wait)=true →
 ∃ r∈rows,r.source=i ∧ r.move=m ∧ r.ticket=t

end C4.Generated.Native2
