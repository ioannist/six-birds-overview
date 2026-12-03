import EffectiveReceipts.Effective.JumpStrictness

/-! Fixed verifier, explicit semidecision, and two-sided halting adequacy.
Correctness of generated certificates and equality of the accepted language
are different hypotheses. The impossible class is stated explicitly. -/
namespace EffectiveReceipts.Verifier
open OracleCode EffectiveReceipts.Effective
open EffectiveReceipts.Effective.Decision

structure EffectiveVerifier (A : Oracle) where
  code : Code
  check : Nat → Nat → Bool
  evaluation : ∀n p,sem A code (Nat.pair n p)=Part.some (bit (check n p))

def Accepted {A} (V : EffectiveVerifier A) : Set Nat := {n | ∃p,V.check n p=true}

/-- The generator can use any information or computation whatsoever; only its
emitted certificate pair and the fixed verifier's acceptance matter here. -/
theorem fixed_ceiling {I : Type*} {O : Oracle} (V : EffectiveVerifier O)
    (G : I → Option (Nat×Nat))
    (checked : ∀ i n p, G i = some (n,p) → V.check n p=true) :
    {n | ∃ i p, G i = some (n,p)} ⊆ Accepted V := by
  rintro n ⟨i,p,hi⟩
  exact ⟨p,checked i n p hi⟩

theorem generator_complete_iff {I : Type*} {O : Oracle} (V : EffectiveVerifier O)
    (G : I → Option (Nat×Nat))
    (checked : ∀ i n p, G i = some (n,p) → V.check n p=true) :
    {n | ∃ i p, G i = some (n,p)}=Accepted V ↔
      ∀ n∈Accepted V, ∃ i p, G i = some (n,p) := by
  constructor
  · intro h n hn;rw [←h] at hn;exact hn
  · intro cover
    exact Set.Subset.antisymm (fixed_ceiling V G checked) cover

def semidecider {A} (V : EffectiveVerifier A) : Code :=
  .mu (.comp Generated.iszero.toCode V.code)

theorem semidecider_domain {A} (V : EffectiveVerifier A) :
    domain A (semidecider V).encode=Accepted V := by
  ext n
  rw [domain_iff_sem_dom,codeOfIndex_encode]
  simp only [semidecider,sem,Nat.rfind_dom]
  constructor
  · rintro ⟨p,hp,_⟩
    exact ⟨p,by simpa [V.evaluation,Prim.sem_toCode,eval_iszero,bit] using hp⟩
  · rintro ⟨p,hp⟩
    refine ⟨p,?_,?_⟩
    · simp [V.evaluation,hp,Prim.sem_toCode,eval_iszero,bit]
    · intro m hm
      simp [V.evaluation,Prim.sem_toCode,eval_iszero,bit]

theorem accepted_ce {A} (V : EffectiveVerifier A) : CE A (Accepted V) :=
  ⟨(semidecider V).encode,semidecider_domain V⟩

/-- Claims are pair(instance,0/1). These are actual total syntax maps. -/
def claimCode (b : Bool) : Code := .pair ident (quote (bit b))
def signedDomain {A} (V : EffectiveVerifier A) (b : Bool) : Set Nat :=
  {n | Nat.pair n (bit b)∈Accepted V}
def signedCode {A} (V : EffectiveVerifier A) (b : Bool) : Code :=
  .comp (semidecider V) (claimCode b)

theorem signedCode_domain {A} (V : EffectiveVerifier A) (b : Bool) :
    domain A (signedCode V b).encode=signedDomain V b := by
  ext n
  simp only [domain_iff_sem_dom,codeOfIndex_encode,signedCode,sem,
    claimCode,sem_ident,sem_quote,Part.bind_some,Part.map_some]
  calc
    (sem A (semidecider V) (Nat.pair n (bit b))).Dom ↔
        Nat.pair n (bit b) ∈ domain A (semidecider V).encode := by
      rw [domain_iff_sem_dom, codeOfIndex_encode]
    _ ↔ n ∈ signedDomain V b := by
      rw [semidecider_domain]
      rfl

def SoundBoth {A} (V : EffectiveVerifier A) : Prop :=
  signedDomain V true ⊆ Jump.Halting A ∧ signedDomain V false ⊆ (Jump.Halting A)ᶜ

def CompleteBoth {A} (V : EffectiveVerifier A) : Prop :=
  Jump.Halting A ⊆ signedDomain V true ∧ (Jump.Halting A)ᶜ ⊆ signedDomain V false

/-- The decider is actual frozen Code, even before the adequacy proof is used. -/
def adequateDecisionCode {A} (V : EffectiveVerifier A) : Code :=
  raceCode (signedCode V true).encode (signedCode V false).encode

theorem adequacy_constructs_decider {A} (V : EffectiveVerifier A)
    (hs : SoundBoth V) (hc : CompleteBoth V) :
    sem A (adequateDecisionCode V)=
      characteristic (Decision.setOracle (Jump.Halting A)) := by
  apply race_decides
  · exact (signedCode_domain V true).trans (Set.Subset.antisymm hs.1 hc.1)
  · exact (signedCode_domain V false).trans (Set.Subset.antisymm hs.2 hc.2)

theorem no_final_halting_auditor {A} (V : EffectiveVerifier A) :
    ¬(SoundBoth V ∧ CompleteBoth V) := by
  rintro ⟨hs,hc⟩
  exact Jump.strict A ⟨adequateDecisionCode V,adequacy_constructs_decider V hs hc⟩

/-- For every sound base-effective verifier there is a true sign with no
certificate. This is a classical existence corollary, not a computable missing-
claim selector, nor a theorem about every restricted audit vocabulary. -/
theorem true_missing_signed_claim {A} (V : EffectiveVerifier A) (hs : SoundBoth V) :
    ∃n, (n∈Jump.Halting A ∧ n∉signedDomain V true) ∨
        (n∉Jump.Halting A ∧ n∉signedDomain V false) := by
  classical
  by_contra h
  apply no_final_halting_auditor V
  refine ⟨hs,?_,?_⟩
  · intro n hn
    by_contra hn'
    exact h ⟨n,Or.inl ⟨hn,hn'⟩⟩
  · intro n hn
    by_contra hn'
    exact h ⟨n,Or.inr ⟨hn,hn'⟩⟩

/-- A restricted verifier may be total and sound. No impossibility is asserted
without both exact halting-sign adequacy conditions. -/
def rejectAll (A : Oracle) : EffectiveVerifier A where
  code := .zero
  check := fun _ _=>false
  evaluation := by intro n p;rfl

theorem rejectAll_sound (A : Oracle) : SoundBoth (rejectAll A) := by
  constructor <;> intro n hn <;> obtain ⟨p,hp⟩ := hn <;> simp [rejectAll] at hp
end EffectiveReceipts.Verifier
