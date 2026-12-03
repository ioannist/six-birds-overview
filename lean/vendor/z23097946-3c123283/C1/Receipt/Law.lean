import C1.Receipt.Normalizer
import C1.Protocol.Sampling

/-! Law, mathematical selected run, and external authentication are different
subjects. The actual protocol pushforward retains faults and unused suffixes. -/
namespace C1.Receipt
open C1 Execution Protocol FiniteLaw

theorem C1_T5_law_normalized (t : Task nf mf nb mb) (μ : Law Fixture) :
    expect (experiment t μ) (fun _ => 1)=1 := (experiment t μ).normalized

theorem C1_T5_law_recorded (t : Task nf mf nb mb) (μ : Law Fixture)
    (judgment : Fixture → Outcome nf nb)
    (h : ∀ f,JudgedWord t.config (fixtureProvider f) t.start t.word (judgment f))
    (test : Outcome nf nb → Rat) :
    expect (experiment t μ) test=expect (FiniteLaw.map μ judgment) test := by
  apply C1_T4_actual_word_pushforward t.config μ fixtureProvider (fun _=>t.start) t.word judgment h

theorem C1_T5_supported_fixture (t : Task nf mf nb mb) (p : Packet nf nb)
    (μ : Law Fixture) (hμ:t.law=some μ) (w:Rat)
    (hf:(t.fixture,w)∈μ.atoms) (hw:0<w) (h:Recorded t p) :
    Meaning t p .sampleCompatible := by
  exact ⟨μ,t.fixture,w,hμ,hf,hw,((C1_T5_recorded_iff t p).mp h).2⟩

/-- Probabilistic composition uses a CONDITIONAL continuation law K(a), not an
independent marginal inferred from different provider names. -/
theorem C1_T5_conditional_append (μ : Law α) (K : α → Law β) (L : β → Law γ)
    (test : γ → Rat) :
    expect (bind (bind μ K) L) test=expect (bind μ (fun a=>bind (K a) L)) test :=
  C1_T4_bind_assoc μ K L test

/-- Same possible sample does not determine the model distribution. -/
def fair : Law Bool := ⟨[(false,1/2),(true,1/2)],by
  intro a w h
  simp only [List.mem_cons,List.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h <;> simp_all,
  by norm_num [expectAtoms]⟩

theorem C1_T5_sample_not_law :
    ((false,(1:Rat)/2)∈fair.atoms ∧ (false,(1:Rat))∈(pure false).atoms) ∧
    mass fair true≠mass (pure false) true := by
  norm_num [fair,FiniteLaw.pure,mass,expect,expectAtoms]

/-- The outcome true is interpreted as failure: a normalized law may assign it
positive mass. Deleting it would change the experiment. -/
theorem C1_T5_failed_sample_valid_law :
    expect fair (fun _=>1)=1 ∧ mass fair true=1/2 ∧ mass fair false=1/2 := by
  norm_num [fair,mass,expect,expectAtoms]

/-- Pushforward equality is witnessed by actual pointwise interpretation and the
same supplied joint law. It does not imply external source authenticity. -/
theorem C1_T5_law_transport (μ : Law α) (ρ : α → β) (a : α → γ) (b : β → γ)
    («local» : ∀ x,b (ρ x)=a x) (test : γ → Rat) :
    expect (FiniteLaw.map (FiniteLaw.map μ ρ) b) test=expect (FiniteLaw.map μ a) test := by
  simp only [expect_map]
  simp_rw [«local»]

end C1.Receipt
