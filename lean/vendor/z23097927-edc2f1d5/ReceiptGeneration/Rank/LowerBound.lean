import ReceiptGeneration.Rank.Certificate

namespace ReceiptGeneration.Rank

theorem no_zero_of_invariant {n a : Nat} (P : Problem n a) (K : List (Fin n))
    (check : invariantCheck P K = true) (x : Fin n)
    (target : x ∈ P.target) (missing : x ∉ K) : ¬ P.Generates [] :=
  invariant_excludes P K check [] (by intro i h; simp at h) x target missing

theorem singleton_excluded {n a : Nat} (P : Problem n a)
    (K L : List (Fin n)) (hK : invariantCheck P K = true) (hL : invariantCheck P L = true)
    (x y : Fin n) (hx : x ∈ P.target) (hy : y ∈ P.target) (nx : x ∉ K) (ny : y ∉ L)
    (cover : ∀ i, provisionCheck P K i = true ∨ provisionCheck P L i = true)
    (i : Fin a) : ¬ P.Generates [i] := by
  rcases cover i with hi | hi
  · exact invariant_excludes P K hK [i] (by
      intro j hj
      have hji : j = i := by simpa only [List.mem_singleton] using hj
      subst j
      exact hi) x hx nx
  · exact invariant_excludes P L hL [i] (by
      intro j hj
      have hji : j = i := by simpa only [List.mem_singleton] using hj
      subst j
      exact hi) y hy ny

/-- Lower bound over ALL lists of admitted providers, including compounds.
The finite invariants are verified against every ground rule and provider. -/
def rankTwoOfCertificates {n a : Nat} (P : Problem n a)
    (i j : Fin a) (trace : List Nat)
    (upper : upperCheck P [i,j] trace = true)
    (K L : List (Fin n)) (hK : invariantCheck P K = true) (hL : invariantCheck P L = true)
    (x y : Fin n) (hx : x ∈ P.target) (hy : y ∈ P.target) (nx : x ∉ K) (ny : y ∉ L)
    (cover : ∀ i, provisionCheck P K i = true ∨ provisionCheck P L i = true) :
    ExactRank P 2 where
  basis := [i,j]
  size_eq := rfl
  generates := upperCheck_sound P [i,j] trace upper
  lower := by
    intro B hB
    cases B with
    | nil => exact False.elim (no_zero_of_invariant P K hK x hx nx hB)
    | cons b bs =>
      cases bs with
      | nil => exact False.elim (singleton_excluded P K L hK hL x y hx hy nx ny cover b hB)
      | cons c cs => simp [List.length_cons]

def rankOneOfCertificates {n a : Nat} (P : Problem n a) (i : Fin a) (trace : List Nat)
    (upper : upperCheck P [i] trace = true) (K : List (Fin n))
    (hK : invariantCheck P K = true) (x : Fin n) (hx : x ∈ P.target) (nx : x ∉ K) :
    ExactRank P 1 where
  basis := [i]
  size_eq := rfl
  generates := upperCheck_sound P [i] trace upper
  lower := by
    intro B hB
    cases B with
    | nil => exact False.elim (no_zero_of_invariant P K hK x hx nx hB)
    | cons b bs => simp

def rankZeroOfCertificate {n a : Nat} (P : Problem n a) (trace : List Nat)
    (upper : upperCheck P [] trace = true) : ExactRank P 0 where
  basis := []
  size_eq := rfl
  generates := upperCheck_sound P [] trace upper
  lower := fun _ _ => Nat.zero_le _

theorem exactRank_unique {n a : Nat} {P : Problem n a} {i j : Nat}
    (r : ExactRank P i) (s : ExactRank P j) : i = j := by
  have h1 := r.lower s.basis s.generates
  have h2 := s.lower r.basis r.generates
  rw [s.size_eq] at h1
  rw [r.size_eq] at h2
  exact Nat.le_antisymm h1 h2

end ReceiptGeneration.Rank
