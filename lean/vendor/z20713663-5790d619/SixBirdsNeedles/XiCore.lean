import SixBirdsNeedles.XiCore.SharpRestriction
import SixBirdsNeedles.XiCore.CoerciveReturn
import SixBirdsNeedles.XiCore.QuantitativeRepair
import SixBirdsNeedles.XiCore.SupportSandwich
import SixBirdsNeedles.XiCore.PositiveRoot
import SixBirdsNeedles.XiCore.SquareRootCoordinates
import SixBirdsNeedles.XiCore.Definitions
import SixBirdsNeedles.XiCore.Compression
import SixBirdsNeedles.XiCore.Capacity
import SixBirdsNeedles.XiCore.ResidualCapacity
import SixBirdsNeedles.XiCore.HilbertKernelXi
import SixBirdsNeedles.XiCore.SourceStep
import SixBirdsNeedles.XiCore.SumFamilyClosure
import SixBirdsNeedles.XiCore.Counterexamples
import SixBirdsNeedles.XiCore.AuditProcessing
import SixBirdsNeedles.XiCore.AuditBridges
import SixBirdsNeedles.XiCore.Positivity
import SixBirdsNeedles.XiCore.OperatorLadders
import SixBirdsNeedles.XiCore.ActualReadout
import SixBirdsNeedles.XiCore.ActualReadoutCounterexamples

/-!
# Xi: finite-dimensional residual calculus and fixed-target Hilbert projection

The public original-energy interface uses `auditCurrency`, `auditResidual`,
and `auditDecoder`. General real/complex Moore–Penrose inverses and energy
coordinates are constructed and their identities are proved. This supersedes
the narrowed rational-matrix Xi modules for new applications.

Exact transport requires currency preservation (with a geometric sufficient
condition available). Defective transport keeps cross terms. Spectral maxima
are over unit vectors. Ladder limits state their defect and return conditions.
The identity-target Hilbert kernel projection agrees with finite Schur XI and
supplies a common subunit-family absorption law. PDE continuation is proved
in the Navier application, not in this general Xi module.
-/
