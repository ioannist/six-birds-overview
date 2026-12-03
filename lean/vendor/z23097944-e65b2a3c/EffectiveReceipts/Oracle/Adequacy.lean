import EffectiveReceipts.Oracle.Evaluation

/-! Operational adequacy. The forward construction lifts finite evaluation trees
through arbitrary continuation suffixes. The reverse proof interprets every
pending frame and proves one-dispatch preservation of partial meaning. -/
namespace EffectiveReceipts.OracleCode
open Part

inductive Advances (A : Oracle) : Config → Config → Prop where
  | refl (s) : Advances A s s
  | cons {s t u q} : step A s=.next t q → Advances A t u → Advances A s u

namespace Advances

theorem trans {A s t u} (h : Advances A s t) (k : Advances A t u) : Advances A s u := by
  induction h with
  | refl => exact k
  | cons hs ht ih => exact .cons hs (ih k)

theorem one {A s t q} (h : step A s=.next t q) : Advances A s t := .cons h (.refl t)

end Advances

mutual
  theorem evaluation_advances {A p x y} (h : Evaluates A p x y) (ks : List Frame) :
      Advances A ⟨.call p x,ks⟩ ⟨.ret y,ks⟩ := by
    cases h with
    | zero | succ | left | right => exact Advances.one rfl
    | ask => exact Advances.one rfl
    | @pair f g x a b hf hg =>
        exact (Advances.one rfl).trans
          ((evaluation_advances hf (.pairLeft g x::ks)).trans
          ((Advances.one rfl).trans
          ((evaluation_advances hg (.pairRight a::ks)).trans (Advances.one rfl))))
    | @comp f g x a b hg hf =>
        exact (Advances.one rfl).trans
          ((evaluation_advances hg (.compose f::ks)).trans
          ((Advances.one rfl).trans (evaluation_advances hf ks)))
    | @prec_zero f g a v hf =>
        exact (Advances.one (q := none) (by simp [step])).trans
          ((evaluation_advances hf (.recursion g a 0 0::ks)).trans
          (Advances.one (q := none) (by simp [step])))
    | @prec_succ f g a n v w hp hg =>
        exact (Advances.one (q := none) (by simp [step])).trans
          ((recursion_prefix hp (n+1) (by omega) ks).trans
          ((Advances.one (q := none) (by simp [step])).trans
          ((evaluation_advances hg (.recursion g a (n+1) (n+1)::ks)).trans
          (Advances.one (q := none) (by simp [step])))))
    | search hp hf =>
        exact (Advances.one rfl).trans
          ((search_prefix_advances hp ks).trans
          ((evaluation_advances hf (.search _ x y::ks)).trans
          (Advances.one (q := none) (t := ⟨.ret y, ks⟩) (by simp [step]))))
  termination_by (p.size, 2, x)
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Prod.lex_def]
    all_goals simp [Code.size]
    all_goals first | omega | exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)

  theorem recursion_prefix {A f g a n v}
      (h : Evaluates A (.prec f g) (Nat.pair a n) v)
      (m : Nat) (hnm : n≤m) (ks : List Frame) :
      Advances A ⟨.call f a,.recursion g a m 0::ks⟩
        ⟨.ret v,.recursion g a m n::ks⟩ := by
    generalize hcode : Code.prec f g = p at h
    generalize hinput : Nat.pair a n = input at h
    cases h with
    | zero | succ | left | right | ask | pair | comp | search => simp at hcode
    | @prec_zero f' g' a' v' hf =>
        injection hcode with hff hgg
        subst f'
        subst g'
        rcases Nat.pair_eq_pair.mp hinput with ⟨haa, hn⟩
        subst a'
        subst n
        exact evaluation_advances hf _
    | @prec_succ f' g' a' n' u' v' hp hg =>
        injection hcode with hff hgg
        subst f'
        subst g'
        rcases Nat.pair_eq_pair.mp hinput with ⟨haa, hn⟩
        subst a'
        subst n
        exact (recursion_prefix hp m (by omega) ks).trans
          ((Advances.one (q := none) (by simp [step];omega)).trans
          (evaluation_advances hg (.recursion g a m (n'+1)::ks)))
  termination_by ((Code.prec f g).size, 1, n)
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Prod.lex_def]
    all_goals simp [Code.size]
    all_goals omega

  theorem search_prefix_advances {A f a n} (h : SearchPrefix A f a n) (ks : List Frame) :
      Advances A ⟨.call f (Nat.pair a 0),.search f a 0::ks⟩
        ⟨.call f (Nat.pair a n),.search f a n::ks⟩ := by
    cases h with
    | zero => exact .refl _
    | @succ k v hp hf hn =>
        have he : Evaluates A f (Nat.pair a k) v := evaluates_complete A f _ _ hf
        exact (search_prefix_advances hp ks).trans
          ((evaluation_advances he (.search f a k::ks)).trans
          (Advances.one (q := none) (by simp [step,hn])))
  termination_by (f.size + 1, 1, n)
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Prod.lex_def]
    all_goals simp [Code.size]
    all_goals omega
end

theorem advances_run {A s y} (h : Advances A s ⟨.ret y,[]⟩) :
    ∃n qs k, runTrace A n s=.done y qs k := by
  generalize ht : (⟨.ret y, []⟩ : Config) = t at h
  induction h with
  | refl =>
      cases ht
      exact ⟨1,[],1,rfl⟩
  | @cons s t u q hs ht ih =>
      cases ht
      obtain ⟨n,qs,k,hn⟩ := ih rfl
      exact ⟨n+1,q.toList++qs,k+1,by simp [runTrace,hs,hn,prependResult]⟩

def loopFrom (A : Oracle) (g : Code) (a i : Nat) (n : Nat) (v : Part Nat) : Part Nat :=
  Nat.rec v (fun j prev => prev.bind fun x => sem A g (Nat.pair a (Nat.pair (i+j) x))) n

theorem loopFrom_bind (A g a i n) (v : Part Nat) :
    loopFrom A g a i n v = v.bind (fun x => loopFrom A g a i n (Part.some x)) := by
  induction n with
  | zero => simp [loopFrom]
  | succ n ih =>
      change (loopFrom A g a i n v).bind
        (fun x => sem A g (Nat.pair a (Nat.pair (i+n) x))) = _
      rw [ih]
      simp [loopFrom, Part.bind_assoc]

theorem loopFrom_first (A g a i n v) :
    loopFrom A g a i (n+1) (Part.some v) =
      (sem A g (Nat.pair a (Nat.pair i v))).bind
        (fun w => loopFrom A g a (i+1) n (Part.some w)) := by
  induction n with
  | zero => simp [loopFrom]
  | succ n ih =>
      change (loopFrom A g a i (n+1) (Part.some v)).bind
        (fun x => sem A g (Nat.pair a (Nat.pair (i+(n+1)) x))) = _
      rw [ih]
      simp only [loopFrom, Part.bind_assoc]
      rw [show i + (n + 1) = i + 1 + n by omega]

def seekFrom (A : Oracle) (f : Code) (a i : Nat) : Part Nat :=
  (Nat.rfind (fun n => (sem A f (Nat.pair a (i+n))).map
    (fun v => decide (v = 0)))).map (i+·)

/-- An explicit shifted-minimization unfolding, retaining defined nonzero
results at every earlier index. -/
theorem seekFrom_first (A : Oracle) (f : Code) (a i : Nat) :
    seekFrom A f a i = (sem A f (Nat.pair a i)).bind
      (fun v => if v=0 then Part.some i else seekFrom A f a (i+1)) := by
  apply Part.ext
  intro k
  simp only [seekFrom,Part.mem_map_iff,Part.mem_bind_iff,Nat.mem_rfind]
  constructor
  · rintro ⟨n,⟨hh,hprev⟩,rfl⟩
    cases n with
    | zero =>
        rcases hh with ⟨v,hv,hz⟩
        have hz' : v=0 := by simpa using hz
        exact ⟨v,by simpa using hv,by simp [hz']⟩
    | succ n =>
        rcases hprev (Nat.zero_lt_succ n) with ⟨v,hv,hnz⟩
        have hnz' : v≠0 := by simpa using hnz
        refine ⟨v,by simpa using hv,?_⟩
        simp only [if_neg hnz',Part.mem_map_iff,Nat.mem_rfind]
        refine ⟨n,⟨?_,?_⟩,by omega⟩
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
        · intro j hj
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hprev (Nat.succ_lt_succ hj)
  · rintro ⟨v,hv,hrest⟩
    by_cases hz : v=0
    · have he : k=i := by simpa [hz] using hrest
      subst k
      refine ⟨0,⟨?_,by intro m hm;omega⟩,by simp⟩
      exact ⟨v, by simpa using hv, by simp [hz]⟩
    · rcases (by simpa [hz] using hrest : ∃n,
          (true ∈ (sem A f (Nat.pair a (i+1+n))).map (fun v => decide (v = 0)) ∧
           ∀ {m}, m<n → false ∈ (sem A f (Nat.pair a (i+1+m))).map
             (fun v => decide (v = 0))) ∧
          i+1+n=k) with ⟨n,⟨hn,hm⟩,he⟩
      refine ⟨n+1,⟨?_,?_⟩,by omega⟩
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn
      · intro j hj
        cases j with
        | zero => exact ⟨v, by simpa using hv, by simp [hz]⟩
        | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm (by omega : j<n)

/-- Partial meaning of the actual remaining stack; no termination is assumed. -/
def stackSem (A : Oracle) : List Frame → Nat → Part Nat
  | [],v => Part.some v
  | .pairLeft g x::ks,a => (sem A g x).bind (fun b => stackSem A ks (Nat.pair a b))
  | .pairRight a::ks,b => stackSem A ks (Nat.pair a b)
  | .compose f::ks,v => (sem A f v).bind (stackSem A ks)
  | .recursion g a n i::ks,v =>
      (loopFrom A g a i (n-i) (Part.some v)).bind (stackSem A ks)
  | .search f a i::ks,v =>
      if v=0 then stackSem A ks i else (seekFrom A f a (i+1)).bind (stackSem A ks)

def configSem (A : Oracle) (s : Config) : Part Nat :=
  match s.job with
  | .call p x => (sem A p x).bind (stackSem A s.stack)
  | .ret y => stackSem A s.stack y

theorem step_meaning (A : Oracle) (s : Config) :
    match step A s with
    | .halt y => configSem A s=Part.some y
    | .next t _ => configSem A s=configSem A t := by
  rcases s with ⟨job,ks⟩
  cases job with
  | call p x =>
      cases p with
      | zero | succ | left | right | ask => simp [step,configSem,stackSem,sem]
      | pair f g => simp [step,configSem,stackSem,sem,Part.bind_assoc]
      | comp f g => simp [step,configSem,stackSem,sem,Part.bind_assoc]
      | prec f g =>
          simp only [step,configSem,sem,stackSem,Nat.sub_zero]
          have hl := congrArg (fun z : Part Nat => z.bind (stackSem A ks))
            (loopFrom_bind A g (Nat.unpair x).1 0 (Nat.unpair x).2
              (sem A f (Nat.unpair x).1))
          simpa [loopFrom, Part.bind_assoc] using hl
      | mu f =>
          have hs := seekFrom_first A f x 0
          simp only [seekFrom,Nat.zero_add] at hs
          rw [Part.map_id' (fun _ => rfl)] at hs
          simp only [step, configSem, sem, stackSem, hs]
          rw [Part.bind_assoc]
          apply congrArg (fun k : Nat → Part Nat => (sem A f (Nat.pair x 0)).bind k)
          funext v
          by_cases hv : v = 0 <;> simp [hv, seekFrom]
  | ret v =>
      cases ks with
      | nil => rfl
      | cons k ks =>
          cases k with
          | pairLeft g x | pairRight a | compose f => simp [step,configSem,stackSem]
          | recursion g a n i =>
              by_cases hi : i<n
              · have hn : n-i=(n-(i+1))+1 := by omega
                simp [step,hi,configSem,stackSem,hn,loopFrom_first,Part.bind_assoc]
              · have hn : n-i=0 := by omega
                simp [step,hi,configSem,stackSem,hn,loopFrom]
          | search f a i =>
              by_cases hz : v=0
              · simp [step,hz,configSem,stackSem]
              · simp only [step, hz, configSem, stackSem, if_false]
                rw [seekFrom_first]
                rw [Part.bind_assoc]
                apply congrArg (fun k : Nat → Part Nat =>
                  (sem A f (Nat.pair a (i+1))).bind k)
                funext w
                by_cases hw : w = 0 <;> simp [hw]

theorem trace_run_sound {A n s y qs k} (h : runTrace A n s=.done y qs k) :
    y ∈ configSem A s := by
  induction n generalizing s y qs k with
  | zero => simp [runTrace] at h
  | succ n ih =>
      have hs := step_meaning A s
      cases he : step A s with
      | halt v =>
          simp only [he] at hs
          simp [runTrace,he] at h
          rcases h with ⟨rfl,rfl,rfl⟩
          simp [hs]
      | next t q =>
          simp only [he] at hs
          cases hr : runTrace A n t with
          | pending u us j => simp [runTrace,he,hr,prependResult] at h
          | done v vs j =>
              have hv := ih hr
              simp [runTrace,he,hr,prependResult] at h
              rcases h with ⟨rfl,_,_⟩
              simpa [hs] using hv

theorem run_correct (A : Oracle) (p : Code) (x y : Nat) :
    (∃fuel qs steps, run A fuel p x=.done y qs steps) ↔ y ∈ sem A p x := by
  constructor
  · rintro ⟨n,qs,k,h⟩
    have hh := trace_run_sound (by simpa [run_eq_runTrace] using h)
    simpa [configSem,stackSem] using hh
  · intro h
    have he := evaluates_complete A p x y h
    obtain ⟨n,qs,k,hr⟩ := advances_run (evaluation_advances he [])
    exact ⟨n,qs,k,by simpa [run_eq_runTrace] using hr⟩

theorem domain_iff_sem_dom (A : Oracle) (e x : Nat) :
    x∈domain A e ↔ (sem A (codeOfIndex e) x).Dom := by
  simp only [domain,Set.mem_setOf_eq,evalBounded]
  constructor
  · rintro ⟨n,y,hy⟩
    cases hr : run A n (codeOfIndex e) x with
    | pending s qs k => simp [hr,output?] at hy
    | done z qs k =>
        have hz := (run_correct A (codeOfIndex e) x z).mp ⟨n,qs,k,hr⟩
        exact hz.1
  · intro h
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨n,qs,k,hn⟩ := (run_correct A (codeOfIndex e) x y).mpr hy
    exact ⟨n,y,by simp [hn,output?]⟩

end EffectiveReceipts.OracleCode
