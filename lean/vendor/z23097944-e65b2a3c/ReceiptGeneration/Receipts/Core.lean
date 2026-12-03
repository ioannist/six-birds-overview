import ReceiptGeneration.Formation

namespace ReceiptGeneration.Receipts
universe u v
variable {U : Type u} {G : RuleGrammar U} {B : U → Prop}

structure Event (G : RuleGrammar U) where
  subject : U
  token : Option G.Token
  premises : List U
  primary : SourceRef
  additional : List SourceRef

/-- Sourcing is total on every actual seed/rule witness. The nonempty primary
origin of a rule comes from that rule token, including a nullary token. -/
structure Policy (G : RuleGrammar U) where
  seedOrigin : U → SourceRef
  extras : G.Token → List SourceRef
  uses : (r : G.Token) → List Nat → List (Fin (G.inputs r).length)
  covers : ∀ r path i, i ∈ uses r path

def standardPolicy (G : RuleGrammar U) (seedOrigin : U → SourceRef) : Policy G where
  seedOrigin := seedOrigin
  extras := fun _ => []
  uses := fun r _ => List.finRange (G.inputs r).length
  covers := by intro r path i; simp

def seedEvent (P : Policy G) (x : U) : Event G :=
  ⟨x,none,[],P.seedOrigin x,[]⟩
def ruleEvent (P : Policy G) (r : G.Token) : Event G :=
  ⟨G.output r,some r,G.inputs r,G.origin r,P.extras r⟩

def events (P : Policy G) (path : List Nat) : {x : U} → Derivation G B x → List (Event G)
  | _, .seed x _ => [seedEvent P x]
  | _, .rule r _ ds =>
      (P.uses r path).flatMap (fun i => events P (path ++ [i.val]) (ds i)) ++ [ruleEvent P r]

/-- The inherited history is an external index, not an editable claimed prefix.
Equality binds the full stored history to the actual recursive derivation. -/
structure Receipt (P : Policy G) (inherited : List (Event G)) (x : U) where
  derivation : Derivation G B x
  history : List (Event G)
  bound : history = inherited ++ events P [] derivation

def lift (P : Policy G) (H : List (Event G)) {x : U} (d : Derivation G B x) :
    Receipt (B := B) P H x := ⟨d,H ++ events P [] d,rfl⟩

def erase {P : Policy G} {H : List (Event G)} {x : U} (r : Receipt (B := B) P H x) :
    Derivation G B x := r.derivation

theorem RG_T1_lift (P : Policy G) (H : List (Event G)) {x : U} (d : Derivation G B x) :
    erase (lift P H d) = d := rfl

theorem lift_complete (P : Policy G) (H : List (Event G)) (x : U) :
    Nonempty (Receipt (B := B) P H x) ↔ Closure G B x := by
  constructor
  · rintro ⟨r⟩
    exact (closure_iff_derivable G B x).mpr ⟨erase r⟩
  · intro h
    obtain ⟨d⟩ := (closure_iff_derivable G B x).mp h
    exact ⟨lift P H d⟩

theorem inherited_prefix {P : Policy G} {H : List (Event G)} {x : U}
    (r : Receipt (B := B) P H x) : ∃ suffix, r.history = H ++ suffix :=
  ⟨events P [] r.derivation,r.bound⟩

theorem inherited_occurrence {P : Policy G} {H : List (Event G)} {x : U}
    (r : Receipt (B := B) P H x) (e : Event G) (he : e ∈ H) : e ∈ r.history := by
  rw [r.bound]
  exact List.mem_append_left _ he

theorem rule_origin_present (P : Policy G) (path : List Nat) (r : G.Token)
    (hr : G.allowed r)
    (ds : (i : Fin (G.inputs r).length) → Derivation G B ((G.inputs r).get i)) :
    ruleEvent P r ∈ events P path (Derivation.rule r hr ds) ∧
    (ruleEvent P r).primary = G.origin r := by
  constructor
  · simp [events]
  · rfl

theorem child_events_preserved (P : Policy G) (path : List Nat) (r : G.Token)
    (hr : G.allowed r)
    (ds : (i : Fin (G.inputs r).length) → Derivation G B ((G.inputs r).get i))
    (i : Fin (G.inputs r).length) (e : Event G)
    (he : e ∈ events P (path ++ [i.val]) (ds i)) :
    e ∈ events P path (Derivation.rule r hr ds) := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨i,P.covers r path i,he⟩

/- No field or theorem converts this mathematical receipt to occurrence or
Paper 7 FullRealizationCredit. Those objects are not constructed in Phase 1. -/
end ReceiptGeneration.Receipts
