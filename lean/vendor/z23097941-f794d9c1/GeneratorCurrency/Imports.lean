import C1.Ported
import C2.Interfaces
import C4.Square.Exact
import P15.Core.Presentation
import TypedWhy.Basic
import AuditSurvival.Basic
import SelfCarried.General.Support
import AccessRank.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import C2.Clocks.Examples
import C2.Clocks.Calibration
import C2.Resources.Transfers
import C4.History.Core
import SelfCarried.General.Density
import AccessRank.General.J5
import TypedWhy.NormalForm.Constructor

#check C1.semanticClosure
#check C2.C2_T1_used_roundtrip
#check C4.Square.C4_T1_restrict
#check P15.Presentation.P15_T1_generator_defined
#check TypedWhy.sourceVersion_preserved
#check AuditSurvival.AuditClass
#check SelfCarried.Rules.G_mono_plain
#check AccessRank.LinearAccess.accessRank_eq_readout_range

#check Matrix.transpose
#check Matrix.inv
#check dotProduct
#check Matrix.toBilin'

-- K1–K7 import contracts used by the witness and later theorem modules.
#check C2.Clocks.Examples.C2_T2_triangle_obstructed
#check C2.Clocks.C2_T2_obstruction_excludes
#check C2.Clocks.C2_T2_actual_delay
#check C2.Clocks.C2_T2_gauge_preserves_delay
#check C2.Clocks.C2_T2_offsets_not_delay
#check C2.Resources.C2_T4_internal_cancel
#check C2.Resources.C2_T4_local_sum
#check C4.History.C4_T5_telescope
#check C4.History.C4_T5_vector_telescope
#check SelfCarried.Run.safe_window_has_output
#check AccessRank.General.c2_cycle_criterion_as_d2
#check TypedWhy.WhyDiagnostics
#check TypedWhy.WhyReceipt
#check TypedWhy.MeetsGrade
