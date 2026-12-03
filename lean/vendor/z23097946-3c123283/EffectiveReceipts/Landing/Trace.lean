import EffectiveReceipts.Oracle.Adequacy

/-! Query-relevant successful evaluation. The machine connection is proved by
finite segments above an arbitrary continuation, not by resetting a simulator. -/
namespace EffectiveReceipts.Landing
open OracleCode

mutual
inductive Traced (A : Oracle) : Code → Nat → Nat → List Query → Prop where
  | zero (x) : Traced A .zero x 0 []
  | succ (x) : Traced A .succ x (x+1) []
  | left (x) : Traced A .left x (Nat.unpair x).1 []
  | right (x) : Traced A .right x (Nat.unpair x).2 []
  | ask (x) : Traced A .ask x (bit (A x)) [⟨x,A x⟩]
  | pair {f g x a b s t} : Traced A f x a s → Traced A g x b t →
      Traced A (.pair f g) x (Nat.pair a b) (s++t)
  | comp {f g x a b s t} : Traced A g x a s → Traced A f a b t →
      Traced A (.comp f g) x b (s++t)
  | prec_zero {f g a v s} : Traced A f a v s →
      Traced A (.prec f g) (Nat.pair a 0) v s
  | prec_succ {f g a n v w s t} : Traced A (.prec f g) (Nat.pair a n) v s →
      Traced A g (Nat.pair a (Nat.pair n v)) w t →
      Traced A (.prec f g) (Nat.pair a (n+1)) w (s++t)
  | search {f a k s t} : TracePrefix A f a k s →
      Traced A f (Nat.pair a k) 0 t → Traced A (.mu f) a k (s++t)
inductive TracePrefix (A : Oracle) : Code → Nat → Nat → List Query → Prop where
  | zero : TracePrefix A f a 0 []
  | succ {k v s t} : TracePrefix A f a k s → Traced A f (Nat.pair a k) v t →
      v≠0 → TracePrefix A f a (k+1) (s++t)
end

mutual
 theorem Traced.erase {A p x y qs} (h : Traced A p x y qs) : Evaluates A p x y := by
  cases h with
  | zero => exact .zero _
  | succ => exact .succ _
  | left => exact .left _
  | right => exact .right _
  | ask => exact .ask _
  | pair a b => exact .pair a.erase b.erase
  | comp a b => exact .comp a.erase b.erase
  | prec_zero h => exact .prec_zero h.erase
  | prec_succ a b => exact .prec_succ a.erase b.erase
  | search a b => exact .search a.erase b.erase
 termination_by (p.size, 2, x)
 decreasing_by
   all_goals simp_wf
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals first | omega | exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
 theorem TracePrefix.erase {A f a n qs} (h : TracePrefix A f a n qs) : SearchPrefix A f a n := by
  generalize hcode : f = f' at h
  generalize hinput : a = a' at h
  cases h with
  | zero =>
      subst f'
      subst a'
      exact .zero
  | @succ f' a' k v s t hp ht hn =>
      subst f'
      subst a'
      exact .succ (TracePrefix.erase hp) (evaluates_sound (Traced.erase ht)) hn
 termination_by (f.size + 1, 1, n)
 decreasing_by
   all_goals simp_wf
   all_goals subst_vars
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals omega
end

theorem Traced.sound {A p x y qs} (h : Traced A p x y qs) : y ∈ sem A p x :=
  evaluates_sound h.erase

mutual
 theorem traced_of_evaluates {A p x y} (h : Evaluates A p x y) :
     ∃qs, Traced A p x y qs := by
  cases h with
  | zero => exact ⟨[],.zero _⟩
  | succ => exact ⟨[],.succ _⟩
  | left => exact ⟨[],.left _⟩
  | right => exact ⟨[],.right _⟩
  | ask => exact ⟨_,.ask _⟩
  | pair a b =>
      obtain ⟨s,hs⟩ := traced_of_evaluates a
      obtain ⟨t,ht⟩ := traced_of_evaluates b
      exact ⟨s++t,.pair hs ht⟩
  | comp a b =>
      obtain ⟨s,hs⟩ := traced_of_evaluates a
      obtain ⟨t,ht⟩ := traced_of_evaluates b
      exact ⟨s++t,.comp hs ht⟩
  | prec_zero h => obtain ⟨s,hs⟩ := traced_of_evaluates h; exact ⟨s,.prec_zero hs⟩
  | prec_succ a b =>
      obtain ⟨s,hs⟩ := traced_of_evaluates a
      obtain ⟨t,ht⟩ := traced_of_evaluates b
      exact ⟨s++t,.prec_succ hs ht⟩
  | search a b =>
      obtain ⟨s,hs⟩ := traced_prefix a
      obtain ⟨t,ht⟩ := traced_of_evaluates b
      exact ⟨s++t,.search hs ht⟩
 termination_by (p.size, 2, x)
 decreasing_by
   all_goals simp_wf
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals first | omega | exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
 theorem traced_prefix {A f a n} (h : SearchPrefix A f a n) :
     ∃qs, TracePrefix A f a n qs := by
  generalize hcode : f = f' at h
  generalize hinput : a = a' at h
  cases h with
  | zero =>
      subst f'
      subst a'
      exact ⟨[],.zero⟩
  | @succ k v hp hv hn =>
      subst f'
      subst a'
      obtain ⟨s,hs⟩ := traced_prefix hp
      obtain ⟨t,ht⟩ := traced_of_evaluates (evaluates_complete _ _ _ _ hv)
      exact ⟨s++t,.succ hs ht hn⟩
 termination_by (f.size + 1, 1, n)
 decreasing_by
   all_goals simp_all [Prod.lex_def, Code.size]
   all_goals omega
end

inductive Segment (A : Oracle) : Config → Config → List Query → Prop where
  | refl (s) : Segment A s s []
  | cons {s t u q qs} : step A s=.next t q → Segment A t u qs →
      Segment A s u (q.toList++qs)

 theorem Segment.trans {A s t u qs rs} (h : Segment A s t qs)
     (k : Segment A t u rs) : Segment A s u (qs++rs) := by
  induction h with
  | refl => simpa using k
  | cons hs ht ih => simpa [List.append_assoc] using Segment.cons hs (ih k)

 theorem Segment.one {A s t q} (h : step A s=.next t q) : Segment A s t q.toList := by
  simpa using Segment.cons h (Segment.refl t)

mutual
 theorem Traced.segment {A p x y qs} (h : Traced A p x y qs) (ks : List Frame) :
     Segment A ⟨.call p x,ks⟩ ⟨.ret y,ks⟩ qs := by
  cases h with
  | zero | succ | left | right => exact Segment.one (q := none) rfl
  | ask => exact Segment.one (q := some ⟨x, A x⟩) rfl
  | @pair f g x a b s t hf hg =>
      simpa [List.append_assoc] using (Segment.one (q := none) rfl).trans
        ((hf.segment (.pairLeft g x::ks)).trans ((Segment.one (q := none) rfl).trans
        ((hg.segment (.pairRight a::ks)).trans (Segment.one (q := none) rfl))))
  | @comp f g x a b s t hg hf =>
      simpa using (Segment.one (q := none) rfl).trans ((hg.segment (.compose f::ks)).trans
        ((Segment.one (q := none) rfl).trans (hf.segment ks)))
  | @prec_zero f g a v s hf =>
      simpa using (Segment.one (q := none) (by simp [step])).trans
        ((hf.segment (.recursion g a 0 0::ks)).trans
          (Segment.one (q := none) (by simp [step])))
  | @prec_succ f g a n v w s t hp hg =>
      simpa [List.append_assoc] using (Segment.one (q := none) (by simp [step])).trans
        ((trace_recursion_prefix hp (n+1) (by omega) ks).trans
        ((Segment.one (q := none) (by simp [step])).trans
        ((hg.segment (.recursion g a (n+1) (n+1)::ks)).trans
        (Segment.one (q := none) (by simp [step])))))
  | search hp hf =>
      simpa [List.append_assoc] using (Segment.one (q := none) rfl).trans
        ((trace_search_prefix hp ks).trans
        ((hf.segment (.search _ x y::ks)).trans
          (Segment.one (q := none) (t := ⟨.ret y, ks⟩) (by simp [step]))))
 termination_by (p.size, 2, x)
 decreasing_by
   all_goals simp_wf
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals first | omega | exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
 theorem trace_recursion_prefix {A f g a n v qs}
     (h : Traced A (.prec f g) (Nat.pair a n) v qs)
     (m : Nat) (hnm : n≤m) (ks : List Frame) :
     Segment A ⟨.call f a,.recursion g a m 0::ks⟩
       ⟨.ret v,.recursion g a m n::ks⟩ qs := by
  generalize hcode : Code.prec f g = p at h
  generalize hinput : Nat.pair a n = input at h
  cases h with
  | zero | succ | left | right | ask | pair | comp | search => simp at hcode
  | @prec_zero f' g' a' v' qs' hf =>
      injection hcode with hff hgg
      subst f'
      subst g'
      rcases Nat.pair_eq_pair.mp hinput with ⟨haa, hn⟩
      subst a'
      subst n
      exact hf.segment _
  | @prec_succ f' g' a' n' u' v' s t hp hg =>
      injection hcode with hff hgg
      subst f'
      subst g'
      rcases Nat.pair_eq_pair.mp hinput with ⟨haa, hn⟩
      subst a'
      subst n
      exact (trace_recursion_prefix hp m (by omega) ks).trans
        ((Segment.one (q := none) (by simp [step];omega)).trans
        (hg.segment (.recursion g a m (n'+1)::ks)))
 termination_by ((Code.prec f g).size, 1, n)
 decreasing_by
   all_goals simp_wf
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals omega
 theorem trace_search_prefix {A f a n qs} (h : TracePrefix A f a n qs) (ks : List Frame) :
     Segment A ⟨.call f (Nat.pair a 0),.search f a 0::ks⟩
       ⟨.call f (Nat.pair a n),.search f a n::ks⟩ qs := by
  generalize hcode : f = f' at h
  generalize hinput : a = a' at h
  cases h with
  | zero =>
      subst f'
      subst a'
      exact .refl _
  | @succ f' a' k v s t hp hf hn =>
      subst f'
      subst a'
      simpa [List.append_assoc] using (trace_search_prefix hp ks).trans
        ((hf.segment (.search f a k::ks)).trans
          (Segment.one (q := none) (by simp [step,hn])))
 termination_by (f.size + 1, 1, n)
 decreasing_by
   all_goals simp_wf
   all_goals subst_vars
   all_goals simp only [Prod.lex_def]
   all_goals simp [Code.size]
   all_goals omega
end

 theorem Segment.run {A s y qs} (h : Segment A s ⟨.ret y,[]⟩ qs) :
     ∃n k,runTrace A n s=.done y qs k := by
  generalize ht : (⟨.ret y, []⟩ : Config) = t at h
  induction h with
  | refl =>
      cases ht
      exact ⟨1,1,rfl⟩
  | @cons s t u q qs hs hu ih =>
      cases ht
      obtain ⟨n,k,hn⟩ := ih rfl
      exact ⟨n+1,k+1,by simp [runTrace,hs,hn,prependResult]⟩

 theorem traced_machine {A p x y qs} : Traced A p x y qs ↔
     ∃n k,run A n p x=.done y qs k := by
  constructor
  · intro h
    obtain ⟨n,k,hn⟩ := (h.segment []).run
    exact ⟨n,k,by simpa [run_eq_runTrace] using hn⟩
  · rintro ⟨n,k,h⟩
    have hy : y∈sem A p x := (run_correct A p x y).mp ⟨n,qs,k,h⟩
    obtain ⟨ts,ht⟩ := traced_of_evaluates (evaluates_complete A p x y hy)
    obtain ⟨m,l,hm⟩ := (ht.segment []).run
    have hu := run_success_unique h (by simpa [run_eq_runTrace] using hm)
    simpa [hu.2.1] using ht

 theorem traced_unique {A p x y z qs ts} (h : Traced A p x y qs)
     (k : Traced A p x z ts) : y=z ∧ qs=ts := by
  obtain ⟨n,i,hn⟩ := traced_machine.mp h
  obtain ⟨m,j,hm⟩ := traced_machine.mp k
  have hh := run_success_unique hn hm
  exact ⟨hh.1,hh.2.1⟩

 theorem traced_ident (A : Oracle) (x : Nat) : Traced A ident x x [] := by
  simpa [ident] using Traced.pair (Traced.left (A:=A) x) (Traced.right x)

 theorem traced_quote (A : Oracle) (n x : Nat) : Traced A (quote n) x n [] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [quote.eq_def]
      rcases n with _|_|n
      · exact .zero x
      · exact .comp (.zero x) (.succ 0)
      · have h1 : (Nat.unpair (n+2)).1<n+2 := Nat.unpair_lt (by omega)
        have h2 : (Nat.unpair (n+2)).2<n+2 := by
          have hp := Nat.pair_unpair (n+2)
          have hs := Nat.unpair_add_le (n+2)
          by_contra hc
          have he : (Nat.unpair (n+2)).2=n+2 := by omega
          have hz : (Nat.unpair (n+2)).1=0 := by omega
          rw [he,hz] at hp
          simp [Nat.pair] at hp
        simpa [quote] using Traced.pair (ih _ h1) (ih _ h2)

 def use (qs : List Query) : Nat := (qs.map (fun q=>q.index+1)).foldr max 0
 @[simp] theorem use_append (s t : List Query) : use (s++t)=max (use s) (use t) := by
  induction s with
  | nil => simp [use]
  | cons a s ih =>
      change max (a.index + 1) (use (s ++ t)) =
        max (max (a.index + 1) (use s)) (use t)
      rw [ih, max_assoc]
end EffectiveReceipts.Landing
