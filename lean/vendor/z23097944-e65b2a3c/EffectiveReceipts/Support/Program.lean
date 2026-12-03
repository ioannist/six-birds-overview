import EffectiveReceipts.Receipt.Template

/-! A syntax for computational rule interpretations with named oracle calls.
Substitution is a recursive compiler, not an assumed closure-of-degrees axiom. -/
namespace EffectiveReceipts.Support
open OracleCode

inductive Program (ι : Type*) where
  | zero | succ | left | right
  | call : ι → Program ι
  | pair : Program ι → Program ι → Program ι
  | comp : Program ι → Program ι → Program ι
  | prec : Program ι → Program ι → Program ι
  | mu : Program ι → Program ι

namespace Program

def sem {ι} (O : ι → Nat → Part Nat) : Program ι → Nat → Part Nat
  | .zero,_ => Part.some 0
  | .succ,x => Part.some (x+1)
  | .left,x => Part.some (Nat.unpair x).1
  | .right,x => Part.some (Nat.unpair x).2
  | .call i,x => O i x
  | .pair f g,x => (sem O f x).bind (fun a=>(sem O g x).map (Nat.pair a))
  | .comp f g,x => (sem O g x).bind (sem O f)
  | .prec f g,x =>
      let (a,n) := Nat.unpair x
      Nat.rec (sem O f a) (fun i z=>z.bind (fun v=>sem O g (Nat.pair a (Nat.pair i v)))) n
  | .mu f,x => Nat.rfind (fun k =>
      (sem O f (Nat.pair x k)).map (fun v => decide (v = 0)))

def substitute {ι κ} (σ : ι → Program κ) : Program ι → Program κ
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .call i => σ i
  | .pair f g => .pair (substitute σ f) (substitute σ g)
  | .comp f g => .comp (substitute σ f) (substitute σ g)
  | .prec f g => .prec (substitute σ f) (substitute σ g)
  | .mu f => .mu (substitute σ f)

theorem substitute_correct {ι κ} (O : κ→Nat→Part Nat) (σ : ι→Program κ) (p : Program ι) :
    sem O (substitute σ p)=sem (fun i=>sem O (σ i)) p := by
  induction p with
  | zero | succ | left | right | call => rfl
  | pair f g hf hg | comp f g hf hg => funext x; simp [sem,substitute,hf,hg]
  | prec f g hf hg => funext x; simp [sem,substitute,hf,hg]
  | mu f hf => funext x; simp [sem,substitute,hf]

/-- Equality is required only at the finitely many syntactic calls actually used. -/
def calls {ι} [DecidableEq ι] : Program ι → Finset ι
  | .zero | .succ | .left | .right => ∅
  | .call i => {i}
  | .pair f g | .comp f g | .prec f g => calls f ∪ calls g
  | .mu f => calls f

theorem sem_congr_calls {ι} [DecidableEq ι] {O P : ι→Nat→Part Nat}
    (p : Program ι) (h : ∀i∈p.calls,O i=P i) : sem O p=sem P p := by
  induction p with
  | zero | succ | left | right => rfl
  | call i => exact h i (by simp [calls])
  | pair f g hf hg | comp f g hf hg | prec f g hf hg =>
      have h1 := hf (fun i hi=>h i (Finset.mem_union_left _ hi))
      have h2 := hg (fun i hi=>h i (Finset.mem_union_right _ hi))
      funext x; simp [sem,h1,h2]
  | mu f hf => funext x; simp [sem,hf h]

theorem calls_substitute {ι κ} [DecidableEq ι] [DecidableEq κ]
    (σ : ι→Program κ) (p : Program ι) :
    (substitute σ p).calls=p.calls.biUnion (fun i=>(σ i).calls) := by
  induction p <;> simp_all [substitute,calls,Finset.union_biUnion]

/-- Compile to the unchanged nine-constructor language once the finitely many
named calls have actual frozen-code implementations. -/
def compile {ι} (σ : ι → Code) : Program ι → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .call i => σ i
  | .pair f g => .pair (compile σ f) (compile σ g)
  | .comp f g => .comp (compile σ f) (compile σ g)
  | .prec f g => .prec (compile σ f) (compile σ g)
  | .mu f => .mu (compile σ f)

theorem compile_correct {ι} (A : Oracle) (σ : ι→Code) (p : Program ι) :
    OracleCode.sem A (compile σ p)=sem (fun i=>OracleCode.sem A (σ i)) p := by
  induction p <;> funext x <;> simp_all [compile,sem,OracleCode.sem]
end Program

/-- None is the fixed base; Some s is versioned external source key s. -/
abbrev NamedProgram := Program (Option Nat)

def namedEnvironment (A : Oracle) (sources : Nat→Oracle) :
    Option Nat→Nat→Part Nat
  | none => characteristic A
  | some s => characteristic (sources s)

def externalCalls (p : NamedProgram) : Finset Nat :=
  p.calls.biUnion (fun o=>match o with | none=>∅ | some s=>{s})

/-- Sparse canonical finite join: channel 0 is the base, channel s+1 is source
s when s∈S. Other channels return false. Query-use need not be uniform in x. -/
def supportJoin (A : Oracle) (sources : Nat→Oracle) (S : Finset Nat) : Oracle := fun z=>
  let (channel,input) := Nat.unpair z
  if channel=0 then A input else if channel-1∈S then sources (channel-1) input else false

def queryCode : Option Nat → Code
  | none => .comp .ask (.pair (quote 0) ident)
  | some s => .comp .ask (.pair (quote (s+1)) ident)

theorem base_query (A : Oracle) (sources : Nat→Oracle) (S : Finset Nat) :
    OracleCode.sem (supportJoin A sources S) (queryCode none)=characteristic A := by
  funext x; simp [queryCode,OracleCode.sem,sem_quote,sem_ident,supportJoin,characteristic]

theorem source_query (A : Oracle) (sources : Nat→Oracle) (S : Finset Nat)
    {s : Nat} (hs:s∈S) :
    OracleCode.sem (supportJoin A sources S) (queryCode (some s))=characteristic (sources s) := by
  funext x; simp [queryCode,OracleCode.sem,sem_quote,sem_ident,supportJoin,characteristic,hs]

theorem finite_join_compiler (A : Oracle) (sources : Nat→Oracle)
    (p : NamedProgram) (S : Finset Nat) (h:externalCalls p⊆S) :
    OracleCode.sem (supportJoin A sources S) (p.compile queryCode)=
      Program.sem (namedEnvironment A sources) p := by
  rw [Program.compile_correct]
  apply Program.sem_congr_calls
  intro o ho
  cases o with
  | none => exact base_query A sources S
  | some s =>
      apply source_query A sources S
      apply h
      exact Finset.mem_biUnion.mpr ⟨some s,ho,by simp⟩
end EffectiveReceipts.Support
