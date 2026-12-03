import ReceiptGeneration.Doctrine

/-! Phase 3. Two explicitly fixed output sorts. The paid copy is a second
physical port for the SAME public observation; it is not a new semantic sensor.
The only hidden-coordinate terminal is sensorY, with an explicit permission. -/
namespace ReceiptGeneration.Probe

inductive ProbeSort where
  | bit | pair
  deriving DecidableEq, Repr

def Value : ProbeSort → Type
  | .bit => Bool
  | .pair => Bool × Bool

structure Input where
  x : Bool
  y : Bool
  u : Bool
  deriving DecidableEq, Repr

def publicValue (z : Input) : Bool := Bool.xor z.x z.u

def richValue (z : Input) : Bool × Bool := (publicValue z,z.y)

inductive Code : ProbeSort → Type where
  | lit (b : Bool) : Code .bit
  | «public» : Code .bit
  | sensorY : Code .bit
  | publicCopy : Code .bit
  | neg : Code .bit → Code .bit
  | conj : Code .bit → Code .bit → Code .bit
  | pair : Code .bit → Code .bit → Code .pair
  | fst : Code .pair → Code .bit
  | snd : Code .pair → Code .bit
  deriving DecidableEq, Repr

structure Environment where
  ySource : Option SourceRef
  copySource : Option SourceRef
  deriving DecidableEq

def publicSource : SourceRef := ⟨20,1⟩
def carriedSource : SourceRef := ⟨21,1⟩
def acquiredSource : SourceRef := ⟨22,1⟩
def copiedSource : SourceRef := ⟨23,1⟩
def librarySource : SourceRef := ⟨24,1⟩
def routeSource : SourceRef := ⟨25,1⟩
def checkerSource : SourceRef := ⟨26,1⟩

def oldEnvironment : Environment := ⟨none,none⟩
def carriedEnvironment : Environment := ⟨some carriedSource,none⟩
def acquiredEnvironment : Environment := ⟨some acquiredSource,none⟩
def copiedEnvironment : Environment := ⟨none,some copiedSource⟩

def admitted (E : Environment) : {s : ProbeSort} → Code s → Bool
  | _, .lit _ => true
  | _, .«public» => true
  | _, .sensorY => E.ySource.isSome
  | _, .publicCopy => E.copySource.isSome
  | _, .neg p => admitted E p
  | _, .conj p q => admitted E p && admitted E q
  | _, .pair p q => admitted E p && admitted E q
  | _, .fst p => admitted E p
  | _, .snd p => admitted E p

/-- Pure mathematical semantics. The public evaluator refuses inadmissible code. -/
def denote : {s : ProbeSort} → Code s → Input → Value s
  | _, .lit b, _ => b
  | _, .«public», z => publicValue z
  | _, .sensorY, z => z.y
  | _, .publicCopy, z => publicValue z
  | _, .neg p, z => !(denote p z)
  | _, .conj p q, z => denote p z && denote q z
  | _, .pair p q, z => (denote p z,denote q z)
  | _, .fst p, z => (denote p z).1
  | _, .snd p, z => (denote p z).2

inductive Op where
  | literal | «public» | sensorY | publicCopy | neg | conj | pair | fst | snd
  deriving DecidableEq, Repr

def rootOp : {s : ProbeSort} → Code s → Op
  | _, .lit _ => .literal
  | _, .«public» => .«public»
  | _, .sensorY => .sensorY
  | _, .publicCopy => .publicCopy
  | _, .neg _ => .neg
  | _, .conj _ _ => .conj
  | _, .pair _ _ => .pair
  | _, .fst _ => .fst
  | _, .snd _ => .snd

def sourceOf (E : Environment) : Op → SourceRef
  | .«public» => publicSource
  | .sensorY => E.ySource.getD acquiredSource
  | .publicCopy => E.copySource.getD copiedSource
  | _ => librarySource

inductive Output where
  | bit (b : Bool)
  | pair (a b : Bool)
  deriving DecidableEq, Repr

def pack : {s : ProbeSort} → Value s → Output
  | .bit,b => .bit b
  | .pair,(a,b) => .pair a b

structure Event where
  op : Op
  source : SourceRef
  output : Output
  deriving DecidableEq

end ReceiptGeneration.Probe
