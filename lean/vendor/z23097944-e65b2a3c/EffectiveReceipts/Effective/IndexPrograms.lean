import EffectiveReceipts.Effective.MacroSemantics

/-! Actual total, oracle-free index construction. Compact syntax sharing is not
an additional code constructor. No natural index is replaced by a hash or DAG ID. -/
namespace EffectiveReceipts.Effective
open OracleCode GeneratedEquations
set_option maxHeartbeats 200000

@[simp] private theorem quoteTag5 : Nat.pair 1 (Nat.pair 1 0) = 5 := rfl

/-- The total-fragment counterpart of the compact Code constant. -/
def quotePrim : (n : Nat) → Prim
  | 0 => .zero
  | 1 => .comp .succ .zero
  | n+2 => .pair (quotePrim (Nat.unpair (n+2)).1) (quotePrim (Nat.unpair (n+2)).2)
termination_by n => n
decreasing_by
  all_goals
    have hs := Nat.unpair_add_le (n+2)
    have hp := Nat.pair_unpair (n+2)
    have hl := Nat.unpair_lt (by omega : 1≤n+2)
    first | omega | (by_contra hge; simp [Nat.pair] at hp; split_ifs at hp <;> nlinarith)

theorem quotePrim_toCode (n : Nat) : (quotePrim n).toCode=OracleCode.quote n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _|_|n
      · simp [quotePrim,OracleCode.quote,Prim.toCode]
      · simp [quotePrim,OracleCode.quote,Prim.toCode]
      · have hl : (Nat.unpair (n+2)).1<n+2 := Nat.unpair_lt (by omega)
        have hr : (Nat.unpair (n+2)).2<n+2 := by
          have hs := Nat.unpair_add_le (n+2)
          have hp := Nat.pair_unpair (n+2)
          by_contra hn
          have he : (Nat.unpair (n+2)).2=n+2 := by omega
          have hz : (Nat.unpair (n+2)).1=0 := by omega
          rw [he,hz] at hp
          simp [Nat.pair] at hp
        simp [quotePrim,OracleCode.quote,Prim.toCode,ih _ hl,ih _ hr]

@[simp] theorem quotePrim_value (A : Oracle) (n x : Nat) :
    Prim.eval A (quotePrim n) x=n := by
  have h := Prim.sem_toCode A (quotePrim n) x
  rw [quotePrim_toCode,sem_quote] at h
  exact Part.some_injective h.symm

theorem quotePrim_pure (n : Nat) : (quotePrim n).noAsk=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _|_|n
      · simp [quotePrim,Prim.noAsk]
      · simp [quotePrim,Prim.noAsk]
      · have hl : (Nat.unpair (n+2)).1<n+2 := Nat.unpair_lt (by omega)
        have hr : (Nat.unpair (n+2)).2<n+2 := by
          have hs := Nat.unpair_add_le (n+2)
          have hp := Nat.pair_unpair (n+2)
          by_contra hn
          have he : (Nat.unpair (n+2)).2=n+2 := by omega
          have hz : (Nat.unpair (n+2)).1=0 := by omega
          rw [he,hz] at hp
          simp [Nat.pair] at hp
        simp [quotePrim,Prim.noAsk,ih _ hl,ih _ hr]

def numeralNode (tag : Nat) (payload : Prim) : Prim :=
  .comp .succ (.pair (quotePrim tag) payload)

@[simp] theorem numeralNode_value (A : Oracle) (tag : Nat) (p : Prim) (x : Nat) :
    Prim.eval A (numeralNode tag p) x=1+Nat.pair tag (Prim.eval A p x) := by
  simp [numeralNode,Prim.eval,Nat.add_comm]

/-- This quotes the syntax, not its denotation. Even an oracle or search node is
turned into ordinary arithmetic on its fixed constructor tag. -/
def syntaxEncoding : Code → Prim
  | .zero => numeralNode 0 .zero
  | .succ => numeralNode 1 .zero
  | .left => numeralNode 2 .zero
  | .right => numeralNode 3 .zero
  | .ask => numeralNode 4 .zero
  | .pair f g => numeralNode 5 (.pair (syntaxEncoding f) (syntaxEncoding g))
  | .comp f g => numeralNode 6 (.pair (syntaxEncoding f) (syntaxEncoding g))
  | .prec f g => numeralNode 7 (.pair (syntaxEncoding f) (syntaxEncoding g))
  | .mu f => numeralNode 8 (syntaxEncoding f)

@[simp] theorem syntaxEncoding_value (A : Oracle) (p : Code) (x : Nat) :
    Prim.eval A (syntaxEncoding p) x=p.encode := by
  induction p <;> simp_all [syntaxEncoding,Prim.eval,Code.encode]

theorem syntaxEncoding_pure (p : Code) : (syntaxEncoding p).noAsk=true := by
  induction p <;> simp_all [syntaxEncoding,numeralNode,Prim.noAsk,quotePrim_pure]

/-- E(n),E(n-1),...,E(0), where E(n)=encode(quote n). -/
def quotedValues : Nat → List Nat
  | 0 => [(OracleCode.quote 0).encode]
  | n+1 => (OracleCode.quote (n+1)).encode :: quotedValues n

theorem quotedValues_nth (n i : Nat) (hi:i≤n) :
    ((quotedValues n)[i]?).getD 0=(OracleCode.quote (n-i)).encode := by
  induction n generalizing i with
  | zero =>
      have hi0 : i=0 := by omega
      subst i
      simp [quotedValues,OracleCode.quote,Code.encode]
  | succ n ih =>
      cases i with
      | zero => simp [quotedValues]
      | succ i => simpa [quotedValues,Nat.add_sub_add_right] using ih i (by omega)

@[simp] theorem quote_step_value (A : Oracle) (n : Nat) :
    Prim.eval A Generated.quoteStep
      (Nat.pair 0 (Nat.pair n (Encoding.listCode (quotedValues n))))=
      Encoding.listCode (quotedValues (n+1)) := by
  rw [quoteStep_unfold]
  simp only [Prim.eval,eval_ident,eval_choose,eval_add,eval_sub,eval_iszero,
    eval_listNth,Nat.unpair_pair,Encoding.listDecode_listCode]
  cases n with
  | zero => norm_num [quotedValues,OracleCode.quote,Code.encode,Encoding.listCode,Nat.pair]
  | succ n =>
      have hl : (Nat.unpair (n+2)).1≤n+1 := Nat.le_of_lt_succ (Nat.unpair_lt (by omega))
      have hr : (Nat.unpair (n+2)).2≤n+1 := by
        have hs := Nat.unpair_add_le (n+2)
        have hp := Nat.pair_unpair (n+2)
        by_contra hn
        have he : (Nat.unpair (n+2)).2=n+2 := by omega
        have hz : (Nat.unpair (n+2)).1=0 := by omega
        rw [he,hz] at hp
        simp [Nat.pair] at hp
      rw [quotedValues_nth _ _ (Nat.sub_le _ _),quotedValues_nth _ _ (Nat.sub_le _ _)]
      rw [Nat.sub_sub_self hl,Nat.sub_sub_self hr]
      simp only [quotedValues,OracleCode.quote,Code.encode,Encoding.listCode,quoteTag5]
      split_ifs <;> simp_all [quoteTag5,Nat.add_comm] <;> omega

@[simp] theorem quote_table_value (A : Oracle) (n : Nat) :
    Prim.eval A Generated.quoteTable n=Encoding.listCode (quotedValues n) := by
  rw [quoteTable_unfold]
  simp only [Prim.eval,eval_ident,Nat.unpair_pair]
  induction n with
  | zero => norm_num [quotedValues,OracleCode.quote,Code.encode,Encoding.listCode,Nat.pair]
  | succ n ih => simpa only [ih] using quote_step_value A n

@[simp] theorem quote_index_value (A : Oracle) (n : Nat) :
    Prim.eval A Generated.quoteIndex n=(OracleCode.quote n).encode := by
  rw [quoteIndex_unfold]
  simp only [Prim.eval,quote_table_value,eval_head]
  cases n <;> simp [quotedValues,Encoding.listCode]

def indexedCode (g b : Nat) : Code :=
  .comp (.mu Generated.checkerIndexed.toCode)
    (.pair (.pair (OracleCode.quote g) (OracleCode.quote b)) ident)

def membershipCode (g : Nat) : Code :=
  .comp (.mu Generated.checkerMembership.toCode) (.pair (OracleCode.quote g) ident)

def finiteRuleCode (p : Nat) : Code :=
  .comp (.mu Generated.finiteRuleBody.toCode) (.pair (OracleCode.quote p) ident)

def u (g b : Nat) : Nat := (indexedCode g b).encode
def v (g : Nat) : Nat := (membershipCode g).encode
def finiteRuleIndex (p : Nat) : Nat := (finiteRuleCode p).encode

section IndexSyntaxBindings
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Literal syntax bindings of the emitted generator. These are definitional
identities, not hypotheses asserting a compiler or evaluator property. -/
theorem u_index_program_syntax : Generated.uIndexProgram =
    numeralNode 6 (.pair
      (numeralNode 8 (syntaxEncoding Generated.checkerIndexed.toCode))
      (numeralNode 5 (.pair
        (numeralNode 5 (.pair (.comp Generated.quoteIndex .left)
          (.comp Generated.quoteIndex .right)))
        (syntaxEncoding ident)))) := by native_decide

theorem v_index_program_syntax : Generated.vIndexProgram =
    numeralNode 6 (.pair
      (numeralNode 8 (syntaxEncoding Generated.checkerMembership.toCode))
      (numeralNode 5 (.pair (.comp Generated.quoteIndex DSL.ident)
        (syntaxEncoding ident)))) := by native_decide

theorem finite_rule_index_program_syntax : Generated.finiteRuleIndexProgram =
    numeralNode 6 (.pair
      (numeralNode 8 (syntaxEncoding Generated.finiteRuleBody.toCode))
      (numeralNode 5 (.pair (.comp Generated.quoteIndex DSL.ident)
        (syntaxEncoding ident)))) := by native_decide

end IndexSyntaxBindings

private theorem checkerIndexedSyntaxNode : Generated.n3860 =
    syntaxEncoding Generated.checkerIndexed.toCode := by native_decide

private theorem checkerMembershipSyntaxNode : Generated.n3956 =
    syntaxEncoding Generated.checkerMembership.toCode := by native_decide

private theorem finiteRuleSyntaxNode : Generated.n4002 =
    syntaxEncoding Generated.finiteRuleBody.toCode := by native_decide

private theorem checkerIndexedSyntaxNode_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n3860 x = Generated.checkerIndexed.toCode.encode :=
  (congrArg (fun p => Prim.eval A p x) checkerIndexedSyntaxNode).trans
    (syntaxEncoding_value A _ x)

private theorem checkerMembershipSyntaxNode_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n3956 x = Generated.checkerMembership.toCode.encode :=
  (congrArg (fun p => Prim.eval A p x) checkerMembershipSyntaxNode).trans
    (syntaxEncoding_value A _ x)

private theorem finiteRuleSyntaxNode_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n4002 x = Generated.finiteRuleBody.toCode.encode :=
  (congrArg (fun p => Prim.eval A p x) finiteRuleSyntaxNode).trans
    (syntaxEncoding_value A _ x)

private theorem n379_quote : Generated.n379 = quotePrim 6 := by native_decide
private theorem n110_quote : Generated.n110 = quotePrim 5 := by native_decide
private theorem n123_quote : Generated.n123 = quotePrim 8 := by native_decide
private theorem n1050_ident : Generated.n1050 = syntaxEncoding ident := by native_decide

@[simp] private theorem n379_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n379 x = 6 :=
  (congrArg (fun p => Prim.eval A p x) n379_quote).trans (quotePrim_value A 6 x)

@[simp] private theorem n110_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n110 x = 5 :=
  (congrArg (fun p => Prim.eval A p x) n110_quote).trans (quotePrim_value A 5 x)

@[simp] private theorem n123_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n123 x = 8 :=
  (congrArg (fun p => Prim.eval A p x) n123_quote).trans (quotePrim_value A 8 x)

@[simp] private theorem n1050_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n1050 x = ident.encode :=
  (congrArg (fun p => Prim.eval A p x) n1050_ident).trans
    (syntaxEncoding_value A ident x)

@[simp] private theorem n1037_value (A : Oracle) (n : Nat) :
    Prim.eval A Generated.n1037 n = (OracleCode.quote n).encode := by
  exact quote_index_value A n

private theorem n3958_syntax : Generated.n3958 =
    numeralNode 8 (syntaxEncoding Generated.checkerIndexed.toCode) := by native_decide

@[simp] private theorem eval_pair_node (A : Oracle) (f g : Prim) (x : Nat) :
    Prim.eval A (.pair f g) x = Nat.pair (Prim.eval A f x) (Prim.eval A g x) := rfl

@[simp] private theorem eval_comp_node (A : Oracle) (f g : Prim) (x : Nat) :
    Prim.eval A (.comp f g) x = Prim.eval A f (Prim.eval A g x) := rfl

@[simp] private theorem eval_succ_node (A : Oracle) (x : Nat) :
    Prim.eval A .succ x = x+1 := rfl

@[simp] private theorem eval_left_pair (A : Oracle) (a b : Nat) :
    Prim.eval A .left (Nat.pair a b) = a := by simp [Prim.eval]

@[simp] private theorem eval_right_pair (A : Oracle) (a b : Nat) :
    Prim.eval A .right (Nat.pair a b) = b := by simp [Prim.eval]

private theorem n1_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n1 x = x+1 :=
  (congrArg (fun p => Prim.eval A p x)
    (show Generated.n1 = Prim.succ from rfl)).trans (eval_succ_node A x)

private theorem n2_pair_value (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.n2 (Nat.pair a b) = a :=
  (congrArg (fun p => Prim.eval A p (Nat.pair a b))
    (show Generated.n2 = Prim.left from rfl)).trans (eval_left_pair A a b)

private theorem n3_pair_value (A : Oracle) (a b : Nat) :
    Prim.eval A Generated.n3 (Nat.pair a b) = b :=
  (congrArg (fun p => Prim.eval A p (Nat.pair a b))
    (show Generated.n3 = Prim.right from rfl)).trans (eval_right_pair A a b)

private theorem n3959_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3959 (Nat.pair g b) = (OracleCode.quote g).encode := by
  calc
    _ = Prim.eval A (.comp Generated.n1037 Generated.n2) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b)) (show Generated.n3959 = _ from rfl)
    _ = Prim.eval A Generated.n1037 (Prim.eval A Generated.n2 (Nat.pair g b)) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1037 g := congrArg _ (n2_pair_value A g b)
    _ = _ := n1037_value A g

private theorem n3960_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3960 (Nat.pair g b) = (OracleCode.quote b).encode := by
  calc
    _ = Prim.eval A (.comp Generated.n1037 Generated.n3) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b)) (show Generated.n3960 = _ from rfl)
    _ = Prim.eval A Generated.n1037 (Prim.eval A Generated.n3 (Nat.pair g b)) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1037 b := congrArg _ (n3_pair_value A g b)
    _ = _ := n1037_value A b

private def quotedPairCode (g b : Nat) :=
  Nat.pair 5 (Nat.pair (OracleCode.quote g).encode (OracleCode.quote b).encode) + 1
private def indexedArgsCode (g b : Nat) :=
  Nat.pair 5 (Nat.pair (quotedPairCode g b) ident.encode) + 1

private theorem n3961_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3961 (Nat.pair g b) =
      Nat.pair (OracleCode.quote g).encode (OracleCode.quote b).encode := by
  calc
    _ = Prim.eval A (.pair Generated.n3959 Generated.n3960) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b)) (show Generated.n3961 = _ from rfl)
    _ = _ := eval_pair_node A _ _ _
    _ = _ := congrArg₂ Nat.pair (n3959_pair_value A g b) (n3960_pair_value A g b)

private theorem n3963_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3963 (Nat.pair g b) = quotedPairCode g b := by
  calc
    _ = Prim.eval A (.comp Generated.n1 (.pair Generated.n110 Generated.n3961)) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b)) (show Generated.n3963 = _ from rfl)
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n110 (Nat.pair g b))
        (Prim.eval A Generated.n3961 (Nat.pair g b))) := rfl
    _ = Nat.pair 5 (Nat.pair (OracleCode.quote g).encode (OracleCode.quote b).encode)+1 := by
      rw [n110_value,n3961_pair_value,n1_value]
    _ = _ := rfl

private theorem n3966_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3966 (Nat.pair g b) = indexedArgsCode g b := by
  calc
    _ = Prim.eval A (.comp Generated.n1
        (.pair Generated.n110 (.pair Generated.n3963 Generated.n1050))) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b)) (show Generated.n3966 = _ from rfl)
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n110 (Nat.pair g b))
        (Nat.pair (Prim.eval A Generated.n3963 (Nat.pair g b))
          (Prim.eval A Generated.n1050 (Nat.pair g b)))) := rfl
    _ = Nat.pair 5 (Nat.pair (quotedPairCode g b) ident.encode)+1 := by
      rw [n110_value,n3963_pair_value,n1050_value,n1_value]
    _ = _ := rfl

private theorem n3958_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n3958 x =
      Nat.pair 8 Generated.checkerIndexed.toCode.encode+1 := by
  have hcode := checkerIndexedSyntaxNode_value A x
  have htag := n123_value A x
  have hp := congrArg₂ Nat.pair htag hcode
  calc
    _ = Prim.eval A (.comp Generated.n1 (.pair Generated.n123 Generated.n3860)) x :=
      congrArg (fun p => Prim.eval A p x)
        (show Generated.n3958 = .comp Generated.n1 (.pair Generated.n123 Generated.n3860) from rfl)
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n123 Generated.n3860) x) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n123 x) (Prim.eval A Generated.n3860 x)) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1
        (Nat.pair 8 Generated.checkerIndexed.toCode.encode) := congrArg _ hp
    _ = Nat.pair 8 Generated.checkerIndexed.toCode.encode+1 := n1_value A _

private theorem n3969_pair_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.n3969 (Nat.pair g b) =
      Nat.pair 6 (Nat.pair (Nat.pair 8 Generated.checkerIndexed.toCode.encode+1)
        (indexedArgsCode g b))+1 := by
  have hpInner := congrArg₂ Nat.pair (n3958_value A (Nat.pair g b))
    (n3966_pair_value A g b)
  have hp := congrArg₂ Nat.pair (n379_value A (Nat.pair g b)) hpInner
  calc
    _ = Prim.eval A (.comp Generated.n1
        (.pair Generated.n379 (.pair Generated.n3958 Generated.n3966))) (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b))
        (show Generated.n3969 = .comp Generated.n1
          (.pair Generated.n379 (.pair Generated.n3958 Generated.n3966)) from rfl)
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n379 (.pair Generated.n3958 Generated.n3966))
          (Nat.pair g b)) := eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n379 (Nat.pair g b))
        (Prim.eval A (.pair Generated.n3958 Generated.n3966) (Nat.pair g b))) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n379 (Nat.pair g b))
        (Nat.pair (Prim.eval A Generated.n3958 (Nat.pair g b))
          (Prim.eval A Generated.n3966 (Nat.pair g b)))) :=
      congrArg (fun z => Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n379 (Nat.pair g b)) z))
        (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1 (Nat.pair 6
        (Nat.pair (Nat.pair 8 Generated.checkerIndexed.toCode.encode+1)
          (indexedArgsCode g b))) := congrArg _ hp
    _ = Nat.pair 6 (Nat.pair (Nat.pair 8 Generated.checkerIndexed.toCode.encode+1)
        (indexedArgsCode g b))+1 := n1_value A _

private theorem indexedCode_encode_generic (p q r : Code) :
    (.comp (.mu p) (.pair (.pair q r) ident) : Code).encode =
      Nat.pair 6 (Nat.pair (Nat.pair 8 p.encode+1)
        (Nat.pair 5 (Nat.pair (Nat.pair 5 (Nat.pair q.encode r.encode)+1)
          ident.encode)+1))+1 := by
  simp only [Code.encode]
  rw [Nat.add_comm 1 (Nat.pair 8 p.encode),
    Nat.add_comm 1 (Nat.pair 5 (Nat.pair q.encode r.encode)),
    Nat.add_comm 1 (Nat.pair 5
      (Nat.pair (Nat.pair 5 (Nat.pair q.encode r.encode) + 1) ident.encode)),
    Nat.add_comm 1 (Nat.pair 6
      (Nat.pair (Nat.pair 8 p.encode + 1)
        (Nat.pair 5 (Nat.pair (Nat.pair 5 (Nat.pair q.encode r.encode) + 1)
          ident.encode) + 1)))]

private theorem n5_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n5 x = x :=
  (congrArg (fun p => Prim.eval A p x)
    (show Generated.n5 = DSL.ident from rfl)).trans (eval_ident A x)

private theorem n3972_value (A : Oracle) (g : Nat) :
    Prim.eval A Generated.n3972 g = (OracleCode.quote g).encode := by
  calc
    _ = Prim.eval A (.comp Generated.n1037 Generated.n5) g :=
      congrArg (fun p => Prim.eval A p g)
        (show Generated.n3972 = .comp Generated.n1037 Generated.n5 from rfl)
    _ = Prim.eval A Generated.n1037 (Prim.eval A Generated.n5 g) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1037 g := congrArg _ (n5_value A g)
    _ = _ := n1037_value A g

private theorem n3975_value (A : Oracle) (g : Nat) :
    Prim.eval A Generated.n3975 g =
      Nat.pair 5 (Nat.pair (OracleCode.quote g).encode ident.encode)+1 := by
  have hp := congrArg₂ Nat.pair (n3972_value A g) (n1050_value A g)
  have hall := congrArg₂ Nat.pair (n110_value A g) hp
  calc
    _ = Prim.eval A (.comp Generated.n1
        (.pair Generated.n110 (.pair Generated.n3972 Generated.n1050))) g :=
      congrArg (fun p => Prim.eval A p g)
        (show Generated.n3975 = .comp Generated.n1
          (.pair Generated.n110 (.pair Generated.n3972 Generated.n1050)) from rfl)
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n110 (.pair Generated.n3972 Generated.n1050)) g) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n110 g)
        (Prim.eval A (.pair Generated.n3972 Generated.n1050) g)) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n110 g)
        (Nat.pair (Prim.eval A Generated.n3972 g) (Prim.eval A Generated.n1050 g))) :=
      congrArg (fun z => Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n110 g) z)) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1
        (Nat.pair 5 (Nat.pair (OracleCode.quote g).encode ident.encode)) := congrArg _ hall
    _ = _ := n1_value A _

private theorem n3971_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n3971 x =
      Nat.pair 8 Generated.checkerMembership.toCode.encode+1 := by
  have hp := congrArg₂ Nat.pair (n123_value A x) (checkerMembershipSyntaxNode_value A x)
  calc
    _ = Prim.eval A (.comp Generated.n1 (.pair Generated.n123 Generated.n3956)) x :=
      congrArg (fun p => Prim.eval A p x)
        (show Generated.n3971 = .comp Generated.n1
          (.pair Generated.n123 Generated.n3956) from rfl)
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n123 Generated.n3956) x) := eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n123 x) (Prim.eval A Generated.n3956 x)) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1
        (Nat.pair 8 Generated.checkerMembership.toCode.encode) := congrArg _ hp
    _ = _ := n1_value A _

private theorem n4004_value (A : Oracle) (x : Nat) :
    Prim.eval A Generated.n4004 x =
      Nat.pair 8 Generated.finiteRuleBody.toCode.encode+1 := by
  have hp := congrArg₂ Nat.pair (n123_value A x) (finiteRuleSyntaxNode_value A x)
  calc
    _ = Prim.eval A (.comp Generated.n1 (.pair Generated.n123 Generated.n4002)) x :=
      congrArg (fun p => Prim.eval A p x)
        (show Generated.n4004 = .comp Generated.n1
          (.pair Generated.n123 Generated.n4002) from rfl)
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n123 Generated.n4002) x) := eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n123 x) (Prim.eval A Generated.n4002 x)) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1
        (Nat.pair 8 Generated.finiteRuleBody.toCode.encode) := congrArg _ hp
    _ = _ := n1_value A _

private theorem unaryRootValue (A : Oracle) (root muNode : Prim) (g c : Nat)
    (hroot : root = .comp Generated.n1
      (.pair Generated.n379 (.pair muNode Generated.n3975)))
    (hmu : Prim.eval A muNode g = Nat.pair 8 c+1) :
    Prim.eval A root g =
      Nat.pair 6 (Nat.pair (Nat.pair 8 c+1)
        (Nat.pair 5 (Nat.pair (OracleCode.quote g).encode ident.encode)+1))+1 := by
  have hpInner := congrArg₂ Nat.pair hmu (n3975_value A g)
  have hp := congrArg₂ Nat.pair (n379_value A g) hpInner
  calc
    _ = Prim.eval A (.comp Generated.n1
        (.pair Generated.n379 (.pair muNode Generated.n3975))) g :=
      congrArg (fun p => Prim.eval A p g) hroot
    _ = Prim.eval A Generated.n1
        (Prim.eval A (.pair Generated.n379 (.pair muNode Generated.n3975)) g) :=
      eval_comp_node A _ _ _
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n379 g)
        (Prim.eval A (.pair muNode Generated.n3975) g)) :=
      congrArg (Prim.eval A Generated.n1) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1 (Nat.pair (Prim.eval A Generated.n379 g)
        (Nat.pair (Prim.eval A muNode g) (Prim.eval A Generated.n3975 g))) :=
      congrArg (fun z => Prim.eval A Generated.n1
        (Nat.pair (Prim.eval A Generated.n379 g) z)) (eval_pair_node A _ _ _)
    _ = Prim.eval A Generated.n1 (Nat.pair 6 (Nat.pair (Nat.pair 8 c+1)
        (Nat.pair 5 (Nat.pair (OracleCode.quote g).encode ident.encode)+1))) := congrArg _ hp
    _ = _ := n1_value A _

private theorem unaryCode_encode_generic (p q : Code) :
    (.comp (.mu p) (.pair q ident) : Code).encode =
      Nat.pair 6 (Nat.pair (Nat.pair 8 p.encode+1)
        (Nat.pair 5 (Nat.pair q.encode ident.encode)+1))+1 := by
  simp only [Code.encode]
  rw [Nat.add_comm 1 (Nat.pair 8 p.encode),
    Nat.add_comm 1 (Nat.pair 5 (Nat.pair q.encode ident.encode)),
    Nat.add_comm 1 (Nat.pair 6 (Nat.pair (Nat.pair 8 p.encode + 1)
      (Nat.pair 5 (Nat.pair q.encode ident.encode) + 1)))]

@[simp] theorem u_index_program_value (A : Oracle) (g b : Nat) :
    Prim.eval A Generated.uIndexProgram (Nat.pair g b)=u g b := by
  calc
    _ = Prim.eval A Generated.n3969 (Nat.pair g b) :=
      congrArg (fun p => Prim.eval A p (Nat.pair g b))
        (show Generated.uIndexProgram = Generated.n3969 from rfl)
    _ = Nat.pair 6 (Nat.pair (Nat.pair 8 Generated.checkerIndexed.toCode.encode+1)
        (indexedArgsCode g b))+1 := n3969_pair_value A g b
    _ = Nat.pair 6 (Nat.pair (Nat.pair 8 Generated.checkerIndexed.toCode.encode+1)
        (Nat.pair 5 (Nat.pair (Nat.pair 5 (Nat.pair (OracleCode.quote g).encode
          (OracleCode.quote b).encode)+1) ident.encode)+1))+1 := by rfl
    _ = (.comp (.mu Generated.checkerIndexed.toCode)
        (.pair (.pair (OracleCode.quote g) (OracleCode.quote b)) ident) : Code).encode :=
      (indexedCode_encode_generic Generated.checkerIndexed.toCode
        (OracleCode.quote g) (OracleCode.quote b)).symm
    _ = (indexedCode g b).encode := rfl
    _ = u g b := rfl

@[simp] theorem v_index_program_value (A : Oracle) (g : Nat) :
    Prim.eval A Generated.vIndexProgram g=v g := by
  calc
    _ = Prim.eval A Generated.n3978 g := congrArg (fun p => Prim.eval A p g)
      (show Generated.vIndexProgram = Generated.n3978 from rfl)
    _ = Nat.pair 6 (Nat.pair
        (Nat.pair 8 Generated.checkerMembership.toCode.encode+1)
        (Nat.pair 5 (Nat.pair (OracleCode.quote g).encode ident.encode)+1))+1 :=
      unaryRootValue A Generated.n3978 Generated.n3971 g
        Generated.checkerMembership.toCode.encode
        (show Generated.n3978 = .comp Generated.n1
          (.pair Generated.n379 (.pair Generated.n3971 Generated.n3975)) from rfl)
        (n3971_value A g)
    _ = (.comp (.mu Generated.checkerMembership.toCode)
        (.pair (OracleCode.quote g) ident) : Code).encode :=
      (unaryCode_encode_generic Generated.checkerMembership.toCode
        (OracleCode.quote g)).symm
    _ = (membershipCode g).encode := rfl
    _ = v g := rfl

@[simp] theorem finite_rule_index_program_value (A : Oracle) (p : Nat) :
    Prim.eval A Generated.finiteRuleIndexProgram p=finiteRuleIndex p := by
  calc
    _ = Prim.eval A Generated.n4007 p := congrArg (fun q => Prim.eval A q p)
      (show Generated.finiteRuleIndexProgram = Generated.n4007 from rfl)
    _ = Nat.pair 6 (Nat.pair
        (Nat.pair 8 Generated.finiteRuleBody.toCode.encode+1)
        (Nat.pair 5 (Nat.pair (OracleCode.quote p).encode ident.encode)+1))+1 :=
      unaryRootValue A Generated.n4007 Generated.n4004 p
        Generated.finiteRuleBody.toCode.encode
        (show Generated.n4007 = .comp Generated.n1
          (.pair Generated.n379 (.pair Generated.n4004 Generated.n3975)) from rfl)
        (n4004_value A p)
    _ = (.comp (.mu Generated.finiteRuleBody.toCode)
        (.pair (OracleCode.quote p) ident) : Code).encode :=
      (unaryCode_encode_generic Generated.finiteRuleBody.toCode
        (OracleCode.quote p)).symm
    _ = (finiteRuleCode p).encode := rfl
    _ = finiteRuleIndex p := rfl

/-- Ordinary total computability is witnessed by oracle-free, search-free code.
The pairing convention converts the binary index constructor to a unary input. -/
theorem u_primitive_recursive : Nat.Primrec (fun n=>u (Nat.unpair n).1 (Nat.unpair n).2) := by
  have h := Prim.eval_primrec Generated.uIndexProgram Generated.uIndexProgram_pure (fun _=>false)
  have he : (Prim.eval (fun _=>false) Generated.uIndexProgram)=
      (fun n=>u (Nat.unpair n).1 (Nat.unpair n).2) := by
    funext n
    simpa using u_index_program_value (fun _=>false) (Nat.unpair n).1 (Nat.unpair n).2
  exact he ▸ h

theorem v_primitive_recursive : Nat.Primrec v := by
  have h := Prim.eval_primrec Generated.vIndexProgram Generated.vIndexProgram_pure (fun _=>false)
  have he : Prim.eval (fun _=>false) Generated.vIndexProgram = v := by
    funext n
    exact v_index_program_value (fun _=>false) n
  exact he ▸ h

theorem finiteRuleIndex_primitive_recursive : Nat.Primrec finiteRuleIndex := by
  have h := Prim.eval_primrec Generated.finiteRuleIndexProgram
    Generated.finiteRuleIndexProgram_pure (fun _=>false)
  have he : Prim.eval (fun _=>false) Generated.finiteRuleIndexProgram = finiteRuleIndex := by
    funext n
    exact finite_rule_index_program_value (fun _=>false) n
  exact he ▸ h

theorem u_computable : Computable (fun n=>u (Nat.unpair n).1 (Nat.unpair n).2) :=
  Partrec.nat_iff.mpr (Nat.Partrec.of_primrec u_primitive_recursive)

theorem v_computable : Computable v :=
  Partrec.nat_iff.mpr (Nat.Partrec.of_primrec v_primitive_recursive)

end EffectiveReceipts.Effective
