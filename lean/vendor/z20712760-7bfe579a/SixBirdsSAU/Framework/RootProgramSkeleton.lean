import SixBirdsSAU.Framework.SignatureTree

/-! Syntax elaboration for the source/pair/return instruction grammar.
Input variable zero and primitive zero must be bound to a source and its
return by the calling typed signature. Unsupported trees are rejected.
The elaborator emits source views, dependency parents, result sorts and
return sites; it supplies no mathematical acceptance or audit evidence. -/
namespace SixBirdsSAU.Framework.RootProgramSkeleton
open SignatureSyntax

inductive NodeKind where
  | source
  | answer
  | pair
  deriving DecidableEq, Repr

inductive SourceRef where
  | direct (node : Nat)
  | pairFirst (node : Nat)
  deriving DecidableEq, Repr

def SourceRef.node : SourceRef → Nat
  | .direct node | .pairFirst node => node

def SourceRef.sort : SourceRef → NodeKind
  | .direct _ => .source
  | .pairFirst _ => .pair

inductive Node where
  | input
  | returned (source : SourceRef)
  | paired (source : SourceRef) (answer : Nat)
  deriving DecidableEq, Repr

def Node.sort : Node → NodeKind
  | .input => .source
  | .returned _ => .answer
  | .paired _ _ => .pair

def Node.parents : Node → List Nat
  | .input => []
  | .returned source => [source.node]
  | .paired source answer => [source.node, answer]

def Node.promoted (node : Node) : Bool := match node.sort with
  | .source | .pair => true
  | .answer => false

inductive Output where
  | source (view : SourceRef)
  | answer (node : Nat)
  | pair (node : Nat)
  deriving DecidableEq, Repr

structure Build where
  nodes : List Node
  output : Output
  deriving DecidableEq, Repr

/-- Functions and general higher-order applications are outside this
trace instruction grammar, even though the term semantics supports them. -/
def elaborate : Tree → List Node → Option Build
  | .bound 0, nodes => some ⟨nodes, .source (.direct 0)⟩
  | .application (.symbol 0) argument, nodes => do
      let source ← elaborate argument nodes
      match source.output with
      | .source view => return ⟨source.nodes ++ [.returned view], .answer source.nodes.length⟩
      | _ => none
  | .pair left right, nodes => do
      let source ← elaborate left nodes
      match source.output with
      | .source view =>
          let answer ← elaborate right source.nodes
          match answer.output with
          | .answer node => return ⟨answer.nodes ++ [.paired view node], .pair answer.nodes.length⟩
          | _ => none
      | _ => none
  | .first p, nodes => do
      let builtPair ← elaborate p nodes
      match builtPair.output with
      | .pair node => return ⟨builtPair.nodes, .source (.pairFirst node)⟩
      | _ => none
  | _, _ => none

def compileProgram (tree : Tree) : Option Build := elaborate tree [.input]

def Build.edge (build : Build) (source target : Fin build.nodes.length) : Prop :=
  source.val ∈ (build.nodes.get target).parents

def Build.readerAllowed (build : Build) (source : SourceRef) : Prop :=
  ∃ node, build.nodes[source.node]? = some node ∧ node.sort = source.sort

def Build.returnSites (build : Build) : List (SourceRef × Nat) :=
  build.nodes.zipIdx.filterMap fun entry => match entry.1 with
    | .returned source => some (source, entry.2)
    | _ => none

def Build.finalSource (build : Build) : Option SourceRef := do
  let .answer final := build.output | none
  let .returned source ← build.nodes[final]? | none
  return source

/-- Fuel bounds this resolver on arbitrary raw builds. Only an input node
or the source component of an emitted pair can yield an original source. -/
def Build.resolveInput (build : Build) : Nat → SourceRef → Option Nat
  | 0, _ => none
  | _ + 1, .direct source => match build.nodes[source]? with
      | some .input => some source
      | _ => none
  | fuel + 1, .pairFirst source => match build.nodes[source]? with
      | some (.paired view _) => build.resolveInput fuel view
      | _ => none

def Build.originalSource (build : Build) : Option Nat :=
  build.finalSource.bind (build.resolveInput build.nodes.length)

end SixBirdsSAU.Framework.RootProgramSkeleton
