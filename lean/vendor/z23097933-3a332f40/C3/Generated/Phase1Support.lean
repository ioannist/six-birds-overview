import C3.Input.FiniteData

/-! Actual Phase-1 finite input, generated from the independently checked C2
carrier. This is literal data, not a new claim that C2's complete native/refinement
obligations have been compiled. Byte-level JSON parsing is outside this type.
Each encoded field is bound below to its literal C2.Live projection. -/
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actionKeyCode (p : Nat × C2.Move) : Nat := 2*p.1 + match p.2 with | .serve=>0 | .wait=>1
def decodeRecoveryKey (k : List Nat) : List Nat := [0,18,10,26,1,2,3,4,5,6,7,14,22,15,8,16,24,32,9].map (fun i=>(k[i]?).getD 0)
def recoveryRow (v : List Nat) : C3.Boundary.Table.Row := ((((List.finRange 5).flatMap (fun i => (C3.Boundary.Views.columns i).map (fun j => (v[j.val]?).getD 0))), v))

end C3.Generated.Phase1Data
