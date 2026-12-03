import ResourceAccessibility.Cost.Profile

namespace ResourceAccessibility

namespace ResourceProfile

/-- The zero operational profile. -/
def zero : ResourceProfile where
  descriptionSize := 0
  onlineTime := 0
  workspace := 0
  inputQueries := 0
  oracleQueries := 0
  setupTime := 0
  storage := 0
  verificationTime := 0
  maintenance := 0
  protocolRounds := 0

/-- Scale a profile for a repeated family of independent uses. -/
def scale (n : Nat) (p : ResourceProfile) : ResourceProfile where
  descriptionSize := p.descriptionSize * n
  onlineTime := p.onlineTime * n
  workspace := p.workspace * n
  inputQueries := p.inputQueries * n
  oracleQueries := p.oracleQueries * n
  setupTime := p.setupTime * n
  storage := p.storage * n
  verificationTime := p.verificationTime * n
  maintenance := p.maintenance * n
  protocolRounds := p.protocolRounds * n

/-- Componentwise addition is monotone in both arguments. -/
theorem add_mono {a a' b b' : ResourceProfile}
    (ha : a ≤ a') (hb : b ≤ b') : add a b ≤ add a' b' := by
  rcases ha with ⟨ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10⟩
  rcases hb with ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10⟩
  exact ⟨Nat.add_le_add ha1 hb1, Nat.add_le_add ha2 hb2,
    Nat.add_le_add ha3 hb3, Nat.add_le_add ha4 hb4,
    Nat.add_le_add ha5 hb5, Nat.add_le_add ha6 hb6,
    Nat.add_le_add ha7 hb7, Nat.add_le_add ha8 hb8,
    Nat.add_le_add ha9 hb9, Nat.add_le_add ha10 hb10⟩

/-- A profile is weakly below itself plus any nonnegative profile. -/
theorem le_add_right (a b : ResourceProfile) : a ≤ add a b := by
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _⟩

@[simp] theorem add_zero (a : ResourceProfile) : add a zero = a := by
  cases a
  rfl

@[simp] theorem zero_add (a : ResourceProfile) : add zero a = a := by
  cases a
  simp [add, zero]

/-- Associativity of the declared componentwise resource accumulation. -/
theorem add_assoc (a b c : ResourceProfile) :
    add (add a b) c = add a (add b c) := by
  cases a
  cases b
  cases c
  simp [add, Nat.add_assoc]

end ResourceProfile

namespace Composition

/-- An explicit representation change between the first program's output and
second program's input. Its operational profile is not silently free. -/
structure IntermediateEncoding (A B : Type) where
  encode : A → B
  profile : ResourceProfile

/-- Conservative sequential cost algebra. Every coordinate is accumulated;
verification remains a separately recorded operation and is zero in raw run
profiles. More refined reuse/max policies require a different named adapter. -/
def operationalCompose (first bridge second : ResourceProfile) : ResourceProfile where
  descriptionSize := first.descriptionSize + bridge.descriptionSize + second.descriptionSize
  onlineTime := first.onlineTime + bridge.onlineTime + second.onlineTime
  workspace := first.workspace + bridge.workspace + second.workspace
  inputQueries := first.inputQueries + bridge.inputQueries + second.inputQueries
  oracleQueries := first.oracleQueries + bridge.oracleQueries + second.oracleQueries
  setupTime := first.setupTime + bridge.setupTime + second.setupTime
  storage := first.storage + bridge.storage + second.storage
  verificationTime := 0
  maintenance := first.maintenance + bridge.maintenance + second.maintenance
  protocolRounds := first.protocolRounds + bridge.protocolRounds + second.protocolRounds

/-- Sequential resource accumulation is monotone in the two executable legs. -/
theorem operationalCompose_mono {a a' b b' bridge : ResourceProfile}
    (ha : a ≤ a') (hb : b ≤ b') :
    operationalCompose a bridge b ≤ operationalCompose a' bridge b' := by
  rcases ha with ⟨ha1,ha2,ha3,ha4,ha5,ha6,ha7,_ha8,ha9,ha10⟩
  rcases hb with ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7,_hb8,hb9,hb10⟩
  exact ⟨Nat.add_le_add (Nat.add_le_add_right ha1 _) hb1,
    Nat.add_le_add (Nat.add_le_add_right ha2 _) hb2,
    Nat.add_le_add (Nat.add_le_add_right ha3 _) hb3,
    Nat.add_le_add (Nat.add_le_add_right ha4 _) hb4,
    Nat.add_le_add (Nat.add_le_add_right ha5 _) hb5,
    Nat.add_le_add (Nat.add_le_add_right ha6 _) hb6,
    Nat.add_le_add (Nat.add_le_add_right ha7 _) hb7,
    Nat.zero_le _,
    Nat.add_le_add (Nat.add_le_add_right ha9 _) hb9,
    Nat.add_le_add (Nat.add_le_add_right ha10 _) hb10⟩

end Composition
end ResourceAccessibility
