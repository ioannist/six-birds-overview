import C3.Generated.Phase1Block00
import C3.Generated.Phase1Block01
import C3.Generated.Phase1Block02
import C3.Generated.Phase1Block03
import C3.Generated.Phase1Block04
import C3.Generated.Phase1Block05
import C3.Generated.Phase1Block06
import C3.Generated.Phase1Block07
import C3.Generated.Phase1Block08
import C3.Generated.Phase1Block09
import C3.Generated.Phase1Block10
import C3.Generated.Phase1Block11
import C3.Generated.Phase1Block12
import C3.Generated.Phase1Block13
import C3.Generated.Phase1Block14
import C3.Generated.Phase1Block15
import C3.Generated.Phase1Block16
import C3.Generated.Phase1Block17
import C3.Generated.Phase1Block18
import C3.Generated.Phase1Block19
import C3.Generated.Phase1Block20
import C3.Generated.Phase1Block21
import C3.Generated.Phase1Block22
import C3.Generated.Phase1Block23
import C3.Generated.Phase1Block24
import C3.Generated.Phase1Block25
import C3.Generated.Phase1Block26
import C3.Generated.Phase1Block27
import C3.Generated.Phase1Block28
import C3.Generated.Phase1Block29

namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nativeStates : List C2.Live := states00 ++ (states01 ++ (states02 ++ (states03 ++ (states04 ++ (states05 ++ (states06 ++ (states07 ++ (states08 ++ (states09 ++ (states10 ++ (states11 ++ (states12 ++ (states13 ++ (states14 ++ (states15 ++ (states16 ++ (states17 ++ (states18 ++ (states19 ++ (states20 ++ (states21 ++ (states22 ++ (states23 ++ (states24 ++ (states25 ++ (states26 ++ (states27 ++ (states28 ++ (states29)))))))))))))))))))))))))))))
def fieldRows : List (List Nat) := fields00 ++ (fields01 ++ (fields02 ++ (fields03 ++ (fields04 ++ (fields05 ++ (fields06 ++ (fields07 ++ (fields08 ++ (fields09 ++ (fields10 ++ (fields11 ++ (fields12 ++ (fields13 ++ (fields14 ++ (fields15 ++ (fields16 ++ (fields17 ++ (fields18 ++ (fields19 ++ (fields20 ++ (fields21 ++ (fields22 ++ (fields23 ++ (fields24 ++ (fields25 ++ (fields26 ++ (fields27 ++ (fields28 ++ (fields29)))))))))))))))))))))))))))))
def nativeCodes : List Nat := nativeCodes00 ++ (nativeCodes01 ++ (nativeCodes02 ++ (nativeCodes03 ++ (nativeCodes04 ++ (nativeCodes05 ++ (nativeCodes06 ++ (nativeCodes07 ++ (nativeCodes08 ++ (nativeCodes09 ++ (nativeCodes10 ++ (nativeCodes11 ++ (nativeCodes12 ++ (nativeCodes13 ++ (nativeCodes14 ++ (nativeCodes15 ++ (nativeCodes16 ++ (nativeCodes17 ++ (nativeCodes18 ++ (nativeCodes19 ++ (nativeCodes20 ++ (nativeCodes21 ++ (nativeCodes22 ++ (nativeCodes23 ++ (nativeCodes24 ++ (nativeCodes25 ++ (nativeCodes26 ++ (nativeCodes27 ++ (nativeCodes28 ++ (nativeCodes29)))))))))))))))))))))))))))))
def actionRows : List Row := actionRows00 ++ (actionRows01 ++ (actionRows02 ++ (actionRows03 ++ (actionRows04 ++ (actionRows05 ++ (actionRows06 ++ (actionRows07 ++ (actionRows08 ++ (actionRows09 ++ (actionRows10 ++ (actionRows11 ++ (actionRows12 ++ (actionRows13 ++ (actionRows14 ++ (actionRows15 ++ (actionRows16 ++ (actionRows17 ++ (actionRows18 ++ (actionRows19 ++ (actionRows20 ++ (actionRows21 ++ (actionRows22 ++ (actionRows23 ++ (actionRows24 ++ (actionRows25 ++ (actionRows26 ++ (actionRows27 ++ (actionRows28 ++ (actionRows29)))))))))))))))))))))))))))))
def actionKeyCodes : List Nat := actionKeyCodes00 ++ (actionKeyCodes01 ++ (actionKeyCodes02 ++ (actionKeyCodes03 ++ (actionKeyCodes04 ++ (actionKeyCodes05 ++ (actionKeyCodes06 ++ (actionKeyCodes07 ++ (actionKeyCodes08 ++ (actionKeyCodes09 ++ (actionKeyCodes10 ++ (actionKeyCodes11 ++ (actionKeyCodes12 ++ (actionKeyCodes13 ++ (actionKeyCodes14 ++ (actionKeyCodes15 ++ (actionKeyCodes16 ++ (actionKeyCodes17 ++ (actionKeyCodes18 ++ (actionKeyCodes19 ++ (actionKeyCodes20 ++ (actionKeyCodes21 ++ (actionKeyCodes22 ++ (actionKeyCodes23 ++ (actionKeyCodes24 ++ (actionKeyCodes25 ++ (actionKeyCodes26 ++ (actionKeyCodes27 ++ (actionKeyCodes28 ++ (actionKeyCodes29)))))))))))))))))))))))))))))
def initialRow : Initial := ⟨32, [⟨7, 6⟩, ⟨65, 7⟩, ⟨123, 2⟩, ⟨181, 1⟩, ⟨479, 2⟩, ⟨537, 1⟩, ⟨859, 6⟩, ⟨917, 7⟩]⟩
def recoveryCode : List C3.Boundary.Table.Row := recoveryCode00 ++ (recoveryCode01 ++ (recoveryCode02 ++ (recoveryCode03 ++ (recoveryCode04 ++ (recoveryCode05 ++ (recoveryCode06 ++ (recoveryCode07 ++ (recoveryCode08 ++ (recoveryCode09 ++ (recoveryCode10 ++ (recoveryCode11 ++ (recoveryCode12 ++ (recoveryCode13 ++ (recoveryCode14 ++ (recoveryCode15 ++ (recoveryCode16 ++ (recoveryCode17 ++ (recoveryCode18 ++ (recoveryCode19 ++ (recoveryCode20 ++ (recoveryCode21 ++ (recoveryCode22 ++ (recoveryCode23 ++ (recoveryCode24 ++ (recoveryCode25 ++ (recoveryCode26 ++ (recoveryCode27 ++ (recoveryCode28 ++ (recoveryCode29)))))))))))))))))))))))))))))
def recoverySource : List C3.Boundary.Table.Row := fieldRows.map recoveryRow
end C3.Generated.Phase1Data
