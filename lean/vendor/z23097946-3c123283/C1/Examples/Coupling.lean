import C1.Access.Law

namespace C1.Coupling
open C1 Weighted LadderCompose Access
open scoped BigOperators

 def independent : Weighted.Row (Bool×Bool):=
   ⟨[((false,false),1),((false,true),1),((true,false),1),((true,true),1)],by decide⟩
 def identical : Weighted.Row (Bool×Bool):=
   ⟨[((false,false),1),((true,true),1)],by decide⟩
 def complementary : Weighted.Row (Bool×Bool):=
   ⟨[((false,true),1),((true,false),1)],by decide⟩
 def first (r:Weighted.Row (Bool×Bool)) (b:Bool) : Rat:=∑ c:Bool,r.law (b,c)
 def second (r:Weighted.Row (Bool×Bool)) (b:Bool) : Rat:=∑ c:Bool,r.law (c,b)
 def equalProbability (r:Weighted.Row (Bool×Bool)) : Rat:=∑ p:Bool×Bool,if p.1=p.2 then r.law p else 0

 theorem C1_T2_same_marginals (b:Bool) :
   first independent b=1/2 ∧ first identical b=1/2 ∧ first complementary b=1/2 ∧
   second independent b=1/2 ∧ second identical b=1/2 ∧ second complementary b=1/2 := by
   cases b <;> native_decide
 theorem C1_T2_distinct_joint_laws :
   equalProbability independent=1/2 ∧ equalProbability identical=1 ∧ equalProbability complementary=0 := by native_decide
 theorem C1_T2_marginals_not_joint : independent.law≠identical.law := by
   intro h
   have he:=congrFun h (false,true)
   norm_num [independent,identical,Weighted.Row.law,weight,total] at he

/-- A source may be fair after averaging over h while deterministically revealing
h conditionally. Distinct source names do not supply the missing conditional law. -/
 def sourceGivenHidden (h:Bool) : Weighted.Row Bool:=Weighted.Row.point h
 theorem C1_T3_conditional_law_needed :
   (sourceGivenHidden false).law true=0 ∧ (sourceGivenHidden true).law true=1 := by native_decide
end C1.Coupling
