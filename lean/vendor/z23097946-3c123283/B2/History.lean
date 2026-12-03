import B2.Certificates

/-! Ordered source/version history. This is a scoped mathematical ledger, not
an authentication theorem. Support is a separate predicate projection.
Precedents: P2 BBR-T4, P12 Receipt.History, and B1 Transport.History. -/
namespace B2.History
open Certificates

structure Event (Payload : Type) where
  source : SourceRef
  payload : Payload

def AppendOnly {α : Type} (old new : List α) : Prop := ∃ tail, new = old ++ tail

theorem append_refl {α : Type} (h : List α) : AppendOnly h h := ⟨[],by simp⟩

theorem append_trans {α : Type} {a b c : List α}
    (hab : AppendOnly a b) (hbc : AppendOnly b c) : AppendOnly a c := by
  obtain ⟨x,rfl⟩ := hab
  obtain ⟨y,rfl⟩ := hbc
  exact ⟨x ++ y,by simp [List.append_assoc]⟩

theorem append_occurrence {α : Type} {a b : List α} (h : AppendOnly a b)
    {x : α} (hx : x ∈ a) : x ∈ b := by
  obtain ⟨tail,rfl⟩ := h
  exact List.mem_append_left _ hx

def transport {α : Type} (ρ : SourceRef → SourceRef) (h : List (Event α)) : List (Event α) :=
  h.map (fun e => ⟨ρ e.source,e.payload⟩)

@[simp] theorem transport_append {α : Type} (ρ : SourceRef → SourceRef)
    (h e : List (Event α)) : transport ρ (h ++ e) = transport ρ h ++ transport ρ e := by
  simp [transport]

@[simp] theorem transport_length {α : Type} (ρ : SourceRef → SourceRef)
    (h : List (Event α)) : (transport ρ h).length = h.length := by simp [transport]

theorem transport_appendOnly {α : Type} (ρ : SourceRef → SourceRef)
    {h k : List (Event α)} (hk : AppendOnly h k) : AppendOnly (transport ρ h) (transport ρ k) := by
  obtain ⟨tail,rfl⟩ := hk
  exact ⟨transport ρ tail,transport_append ρ h tail⟩

def Support {α : Type} (h : List (Event α)) (s : SourceRef) : Prop :=
  ∃ e, e ∈ h ∧ e.source = s

def Relative {α : Type} (h : List (Event α)) (native : SourceRef → Prop) (s : SourceRef) : Prop :=
  Support h s ∧ ¬ native s

def imageNative (ρ : SourceRef → SourceRef) (native : SourceRef → Prop) (s : SourceRef) : Prop :=
  ∃ t, native t ∧ ρ t = s

theorem support_append {α : Type} (a b : List (Event α)) (s : SourceRef) :
    Support (a ++ b) s ↔ Support a s ∨ Support b s := by
  constructor
  · rintro ⟨e,he,hs⟩
    rcases List.mem_append.mp he with ha | hb
    · exact Or.inl ⟨e,ha,hs⟩
    · exact Or.inr ⟨e,hb,hs⟩
  · rintro (⟨e,he,hs⟩ | ⟨e,he,hs⟩)
    · exact ⟨e,List.mem_append_left _ he,hs⟩
    · exact ⟨e,List.mem_append_right _ he,hs⟩

theorem support_transport {α : Type} (ρ : SourceRef → SourceRef)
    (h : List (Event α)) (s : SourceRef) :
    Support (transport ρ h) s ↔ ∃ t, Support h t ∧ ρ t = s := by
  constructor
  · rintro ⟨e,he,hs⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨a.source,⟨a,ha,rfl⟩,hs⟩
  · rintro ⟨t,⟨a,ha,hs⟩,ht⟩
    exact ⟨⟨ρ a.source,a.payload⟩,List.mem_map.mpr ⟨a,ha,rfl⟩,by simpa [hs] using ht⟩

/-- Transport the native identities BEFORE subtracting native support. The
injectivity requirement prevents an imported source collapsing into a native one. -/
theorem B2_T6_relative_transport {α : Type} (ρ : SourceRef → SourceRef)
    (inj : ∀ a b, ρ a = ρ b → a = b) (h : List (Event α))
    (native : SourceRef → Prop) (s : SourceRef) :
    Relative (transport ρ h) (imageNative ρ native) (ρ s) ↔ Relative h native s := by
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨t,ht,he⟩ := (support_transport ρ h (ρ s)).mp hs
    have eq : t = s := inj t s he
    refine ⟨by simpa [eq] using ht,?_⟩
    intro ns
    exact hn ⟨s,ns,rfl⟩
  · rintro ⟨hs,hn⟩
    refine ⟨(support_transport ρ h (ρ s)).mpr ⟨s,hs,rfl⟩,?_⟩
    rintro ⟨t,ht,he⟩
    exact hn (by simpa [inj t s he] using ht)

/-- A common allowed re-presentation renames source IDs but retains each version. -/
def renameId (f : Nat → Nat) (s : SourceRef) : SourceRef := ⟨f s.source,s.version⟩

@[simp] theorem renameId_version (f : Nat → Nat) (s : SourceRef) :
    (renameId f s).version = s.version := rfl

theorem renameId_injective (f : Nat → Nat) (hf : ∀ a b, f a = f b → a = b) :
    ∀ s t, renameId f s = renameId f t → s = t := by
  intro s t h
  have hi := hf s.source t.source (congrArg SourceRef.source h)
  have hv := congrArg SourceRef.version h
  cases s; cases t
  simp only [renameId] at hi hv
  cases hi; cases hv; rfl

def formationEvents {P : Type} : FormationTrace P → List (Event P)
  | .start s p => [⟨s,p⟩]
  | .next t s p => formationEvents t ++ [⟨s,p⟩]

def mapFormation {P Q : Type} (ρ : SourceRef → SourceRef) (f : P → Q) :
    FormationTrace P → FormationTrace Q
  | .start s p => .start (ρ s) (f p)
  | .next t s p => .next (mapFormation ρ f t) (ρ s) (f p)

@[simp] theorem mapFormation_last {P Q : Type} (ρ : SourceRef → SourceRef)
    (f : P → Q) (t : FormationTrace P) : (mapFormation ρ f t).last = f t.last := by
  cases t <;> rfl

/-- Formation itself transports only through explicit allowed-source, seed and
move relations. A history renaming alone is not a semantic transport theorem. -/
theorem B2_T6_formation_transport {P Q : Type} (G : FormationLanguage P)
    (H : FormationLanguage Q) (a b : SourceRef → Prop) (ρ : SourceRef → SourceRef)
    (f : P → Q) (ha : ∀ s, b (ρ s) ↔ a s)
    (hs : ∀ s p, H.seed (ρ s) (f p) ↔ G.seed s p)
    (hm : ∀ s p q, H.move (ρ s) (f p) (f q) ↔ G.move s p q)
    (t : FormationTrace P) :
    ChecksFormation H b (mapFormation ρ f t) ↔ ChecksFormation G a t := by
  induction t with
  | start s p => simp only [mapFormation,ChecksFormation,ha,hs]
  | next t s p ih =>
    simp only [mapFormation,ChecksFormation,mapFormation_last,ha,hm,ih]

end B2.History
