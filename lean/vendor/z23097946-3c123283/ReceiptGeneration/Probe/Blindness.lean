import ReceiptGeneration.Probe.Build

namespace ReceiptGeneration.Probe

/-- Relation that the available ports cannot distinguish. -/
def Agree (E : Environment) (z z' : Input) : Prop :=
  publicValue z = publicValue z' ∧ (E.ySource.isSome = true → z.y = z'.y)

theorem RG_T6_blind {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) (z z' : Input) (h : Agree E z z') :
    denote p z = denote p z' := by
  induction d with
  | lit b => rfl
  | «public» => exact h.1
  | sensorY hy => exact h.2 hy
  | publicCopy hc => exact h.1
  | neg dp ih => exact congrArg Bool.not ih
  | conj dp dq ihp ihq => simp only [denote,ihp,ihq]
  | pair dp dq ihp ihq => exact Prod.ext ihp ihq
  | fst dp ih => exact congrArg Prod.fst ih
  | snd dp ih => exact congrArg Prod.snd ih

/-- The generic constructor-induction version, reused from the actual Phase-1
rule grammar: select X to mean invariance of a denotation under relation B. -/
theorem grammar_blind_invariant {U : Type} (G : RuleGrammar U) (N : U → Prop)
    (I : U → Prop) (hn : ∀ x, N x → I x) (hc : RuleClosed G I) :
    ∀ x, Closure G N x → I x := RG_T1_least G N hn hc

def fullBlind (z z' : Input) : Prop := richValue z = richValue z'

theorem all_builds_full_blind {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) (z z' : Input) (h : fullBlind z z') :
    denote p z = denote p z' := by
  apply RG_T6_blind d z z'
  exact ⟨congrArg Prod.fst h,fun _ => congrArg Prod.snd h⟩

/-- x and u remain individually unobservable even after the y sensor is added. -/
theorem permanent_x_blind {E : Environment} {s : ProbeSort} {p : Code s}
    (d : Build E p) : denote p ⟨false,false,false⟩ = denote p ⟨true,false,true⟩ :=
  all_builds_full_blind d _ _ rfl

theorem no_raw_x {E : Environment} {p : Code .bit} (d : Build E p) :
    ¬ (∀ z, denote p z = z.x) := by
  intro h
  have eq := permanent_x_blind d
  rw [h _,h _] at eq
  cases eq

theorem no_raw_u {E : Environment} {p : Code .bit} (d : Build E p) :
    ¬ (∀ z, denote p z = z.u) := by
  intro h
  have eq := permanent_x_blind d
  rw [h _,h _] at eq
  cases eq

end ReceiptGeneration.Probe
