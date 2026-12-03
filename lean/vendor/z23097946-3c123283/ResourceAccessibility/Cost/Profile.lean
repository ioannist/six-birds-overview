import ResourceAccessibility.Basic

namespace ResourceAccessibility.Cost

structure Budget where
  limit : ResourceProfile
  deriving Repr, DecidableEq, BEq

def Fits (p : ResourceProfile) (b : Budget) : Prop := p ≤ b.limit

structure LifecycleProfile where
  acquisition : ResourceProfile
  setup : ResourceProfile
  perUse : ResourceProfile
  maintenance : ResourceProfile
  historicalReceiptId : String
  deriving Repr, DecidableEq, BEq

def repeatedTotal (life : LifecycleProfile) (uses : Nat) : ResourceProfile :=
  ResourceProfile.add life.acquisition
    (ResourceProfile.add life.setup
      (ResourceProfile.add
        { descriptionSize := life.perUse.descriptionSize * uses
          onlineTime := life.perUse.onlineTime * uses
          workspace := life.perUse.workspace
          inputQueries := life.perUse.inputQueries * uses
          oracleQueries := life.perUse.oracleQueries * uses
          setupTime := life.perUse.setupTime * uses
          storage := life.perUse.storage
          verificationTime := life.perUse.verificationTime * uses
          maintenance := life.perUse.maintenance * uses
          protocolRounds := life.perUse.protocolRounds * uses }
        life.maintenance))

end ResourceAccessibility.Cost
