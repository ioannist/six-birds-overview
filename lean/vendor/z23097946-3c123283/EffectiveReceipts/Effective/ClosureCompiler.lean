import EffectiveReceipts.Effective.CheckerRefinement
import EffectiveReceipts.Effective.IndexPrograms

/-! Uniform domain equations for ACTUAL frozen-code constructors. The effective
compiler does not extract a program from the classical proof-tree existence theorem. -/
namespace EffectiveReceipts.Effective
open OracleCode

/-- Searching a total primitive checker cannot get stuck on an earlier candidate.
This equivalence would be false for an arbitrary partial body. -/
theorem total_search_domain (A : Oracle) (body : Prim) (a : Nat) :
    (sem A (.mu body.toCode) a).Dom ↔
      ∃d,Prim.eval A body (Nat.pair a d)=0 := by
  simp only [sem,Nat.rfind_dom,Prim.sem_toCode]
  constructor
  · rintro ⟨d,hd,_⟩
    exact ⟨d,by simpa using hd⟩
  · rintro ⟨d,hd⟩
    exact ⟨d,by simp [hd],by intro m hm;trivial⟩

theorem indexedCode_sem (A : Oracle) (g b r : Nat) :
    sem A (indexedCode g b) r=
      sem A (.mu Generated.checkerIndexed.toCode) (Nat.pair (Nat.pair g b) r) := by
  simp [indexedCode,sem,sem_quote,sem_ident]

theorem membershipCode_sem (A : Oracle) (g r : Nat) :
    sem A (membershipCode g) r=
      sem A (.mu Generated.checkerMembership.toCode) (Nat.pair g r) := by
  simp [membershipCode,sem,sem_quote,sem_ident]

theorem indexed_compiler_domain (A : Oracle) (g b r : Nat) :
    r∈domain A (u g b) ↔ ∃d,checkCertificate false A g b d r=true := by
  rw [domain_iff_sem_dom]
  simp only [u,codeOfIndex_encode,indexedCode_sem]
  rw [total_search_domain]
  simp only [compiled_indexed_checker]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    cases hc : checkCertificate false A g b d r <;> simp_all
  · rintro ⟨d,hd⟩
    exact ⟨d,by simp [hd]⟩

theorem membership_compiler_domain (O : Oracle) (g r : Nat) :
    r∈domain O (v g) ↔ ∃d,checkCertificate true O g 0 d r=true := by
  rw [domain_iff_sem_dom]
  simp only [v,codeOfIndex_encode,membershipCode_sem]
  rw [total_search_domain]
  simp only [compiled_membership_checker]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    cases hc : checkCertificate true O g 0 d r <;> simp_all
  · rintro ⟨d,hd⟩
    exact ⟨d,by simp [hd]⟩

/-- Both g and b are enumeration/domain indices, not characteristic oracles. -/
theorem uniform_indexed_closure (A : Oracle) (g b : Nat) :
    closure (presentedRules false A g) (domain A b)=domain A (u g b) := by
  ext r
  rw [mem_closure_iff_derivable,indexed_compiler_domain,checker_iff_derivable]
  rfl

@[simp] theorem membership_rules_join (A B : Oracle) (g : Nat) :
    presentedRules true (oracleJoin A B) g=presentedRules false A g := by
  funext F r
  simp only [presentedRules, baseOracle, Bool.false_eq_true,
    if_true, if_false]
  rw [adapt_even_join]

@[simp] theorem membership_seeds_join (A B : Oracle) :
    seedSet true (oracleJoin A B) 0={r | B r=true} := by
  ext r
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [seedSet,oracleJoin,hdiv]

/-- Here B is a MEMBERSHIP oracle. The program v(g) sends seed tests to odd
queries and simulates g using only the even auxiliary channel. -/
theorem uniform_membership_closure (A B : Oracle) (g : Nat) :
    closure (presentedRules false A g) {r | B r=true}=
      domain (oracleJoin A B) (v g) := by
  ext r
  rw [membership_compiler_domain,checker_iff_derivable,
    membership_rules_join,membership_seeds_join]
  exact mem_closure_iff_derivable _ _ _

/-- The promised maps are ordinary total computable, independently of A. -/
theorem uniform_closure_index_exists :
    ∃u₀ : Nat→Nat→Nat,
      Computable (fun n=>u₀ (Nat.unpair n).1 (Nat.unpair n).2) ∧
      ∀A g b, closure (presentedRules false A g) (domain A b)=domain A (u₀ g b) :=
  ⟨u,u_computable,uniform_indexed_closure⟩

theorem uniform_membership_index_exists :
    ∃v₀ : Nat→Nat, Computable v₀ ∧
      ∀A B g, closure (presentedRules false A g) {r | B r=true}=
        domain (oracleJoin A B) (v₀ g) :=
  ⟨v,v_computable,uniform_membership_closure⟩

/-- A successful closure run supplies a finite certificate. Conversely its
existence guarantees eventual success but gives no uniform numerical bound. -/
theorem closure_certificate_normal_form (A : Oracle) (g b r : Nat) :
    r∈closure (presentedRules false A g) (domain A b) ↔
      ∃d,checkCertificate false A g b d r=true := by
  rw [uniform_indexed_closure,indexed_compiler_domain]

end EffectiveReceipts.Effective
