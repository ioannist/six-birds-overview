import InterfacePrice.Basic

namespace InterfacePrice

inductive MoveKind where
  | sourceHistoryRefinement
  | stableSourceCoarsening
  | targetCoarsening
  | liftPrototypeChange
  | sourceSupportEnlargement
  | topObserverChange
  | operatorPackageRewrite
  | identityMove
  deriving Repr, DecidableEq

def addsDistinctions : MoveKind → Bool
  | .sourceHistoryRefinement => true
  | _ => false

def addsIdentifications : MoveKind → Bool
  | .stableSourceCoarsening => true
  | .targetCoarsening => true
  | _ => false

structure MoveContract where
  moveId : String
  name : String
  kind : MoveKind
  fixedCoordinates : List String
  varyingCoordinates : List String
  sourceOwner : String
  formalGrade : FormalTrustGrade
  deriving Repr, DecidableEq

def moveContracts : List MoveContract :=
  [ { moveId := "IP-M1", name := "Source/history refinement",
      kind := .sourceHistoryRefinement,
      fixedCoordinates := ["carrier", "deterministic update", "old observation"],
      varyingCoordinates := ["history interface", "width", "horizon"],
      sourceOwner := "P1/P3", formalGrade := .kernelVerified },
    { moveId := "IP-M2", name := "Stable source coarsening",
      kind := .stableSourceCoarsening,
      fixedCoordinates := ["carrier", "deterministic update"],
      varyingCoordinates := ["source equivalence", "distinction loss"],
      sourceOwner := "P1/P3", formalGrade := .kernelVerified },
    { moveId := "IP-M3", name := "Target coarsening",
      kind := .targetCoarsening,
      fixedCoordinates := ["source lens", "underlying map"],
      varyingCoordinates := ["target readout", "target residual"],
      sourceOwner := "P1/F7", formalGrade := .kernelVerified },
    { moveId := "IP-M4", name := "Lift/prototype change",
      kind := .liftPrototypeChange,
      fixedCoordinates := ["carrier", "reached lens"],
      varyingCoordinates := ["lift", "prototype", "coherence burden"],
      sourceOwner := "P4/P6", formalGrade := .kernelVerified },
    { moveId := "IP-M5", name := "Source-support enlargement",
      kind := .sourceSupportEnlargement,
      fixedCoordinates := ["kernel", "lens", "audit formula"],
      varyingCoordinates := ["source domain", "coverage burden"],
      sourceOwner := "P3/P4/P7", formalGrade := .kernelVerified },
    { moveId := "IP-M6", name := "Top-observer change",
      kind := .topObserverChange,
      fixedCoordinates := ["micro dynamics", "intermediate package"],
      varyingCoordinates := ["top readout", "observer-relative defect"],
      sourceOwner := "P4/P7", formalGrade := .kernelVerified },
    { moveId := "IP-M7", name := "Operator/package rewrite",
      kind := .operatorPackageRewrite,
      fixedCoordinates := ["only explicitly preserved coordinates"],
      varyingCoordinates := ["operator", "assumptions", "apparatus", "genealogy"],
      sourceOwner := "P2/F7", formalGrade := .kernelVerified },
    { moveId := "IP-M8", name := "Identity/no-change move",
      kind := .identityMove,
      fixedCoordinates := ["all package coordinates"],
      varyingCoordinates := [],
      sourceOwner := "InterfacePrice", formalGrade := .kernelVerified } ]

theorem moveContracts_count : moveContracts.length = 8 := by decide

theorem moveContractIds_nodup : (moveContracts.map (fun m => m.moveId)).Nodup := by
  decide

theorem sourceHistoryRefinement_ne_stableSourceCoarsening :
    MoveKind.sourceHistoryRefinement ≠ MoveKind.stableSourceCoarsening := by decide

theorem sourceHistoryRefinement_adds_distinctions :
    addsDistinctions .sourceHistoryRefinement = true := rfl

theorem stableSourceCoarsening_adds_identifications :
    addsIdentifications .stableSourceCoarsening = true := rfl

end InterfacePrice
