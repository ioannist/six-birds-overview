import ReceiptGeneration.Probe.Routes

namespace ReceiptGeneration.Probe

/-- Exhaustive intervention distribution. Every entry has mass 1/8. -/
def inputs : List Input :=
  bits.flatMap fun x => bits.flatMap fun y => bits.map fun u => Input.mk x y u

theorem input_coverage (z : Input) : z ∈ inputs := by
  cases z with
  | mk x y u => cases x <;> cases y <;> cases u <;> simp [inputs,bits]

def errors (target prediction : Input → Bool) : Nat :=
  (inputs.filter fun z => target z != prediction z).length

def minimum8 (xs : List Nat) : Nat := xs.foldr Nat.min 8

def oldErrors (target : Input → Bool) : Nat :=
  minimum8 (bits.flatMap fun a => bits.map fun b =>
    errors target (fun z => tableOne a b (publicValue z)))

def jointErrors (target probe : Input → Bool) : Nat :=
  minimum8 (bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d =>
    errors target (fun z => tableTwo a b c d (publicValue z) (probe z)))

/-- Risk numerator; divide by eight for the exact probability. The complete
all-decoder policy is computed above rather than stored as a utility label. -/
def gainNumerator (target probe : Input → Bool) : Nat :=
  oldErrors target - jointErrors target probe

theorem public_target_no_gain :
    oldErrors publicValue = 0 ∧ jointErrors publicValue (fun z => z.y) = 0 := by decide

theorem sensor_target_gain :
    oldErrors (fun z => z.y) = 4 ∧ jointErrors (fun z => z.y) (fun z => z.y) = 0 := by decide

theorem hidden_raw_target_no_gain :
    oldErrors (fun z => z.x) = 4 ∧ jointErrors (fun z => z.x) (fun z => z.y) = 4 := by decide

theorem RG_T6_utility :
    ¬ PostSem publicValue (fun z : Input => z.y) ∧
    gainNumerator publicValue (fun z => z.y) = 0 ∧
    gainNumerator (fun z => z.y) (fun z => z.y) = 4 := by
  exact ⟨hidden_strict,by decide,by decide⟩

/-- Zero query cost cannot reveal any varying input; this quantifies over all
syntax, not just the returned semantic representatives. -/
theorem zero_queries_constant {s : ProbeSort} (p : Code s) :
    queryCount p = 0 → ∀ z z' : Input, denote p z = denote p z' := by
  induction p with
  | lit b => intro h z z'; rfl
  | «public» => intro h; simp [queryCount] at h
  | sensorY => intro h; simp [queryCount] at h
  | publicCopy => intro h; simp [queryCount] at h
  | neg p ih =>
      intro h z z'
      exact congrArg Bool.not (ih h z z')
  | conj p q ihp ihq =>
      intro h z z'
      change queryCount p + queryCount q = 0 at h
      have hp : queryCount p = 0 := by omega
      have hq : queryCount q = 0 := by omega
      simp only [denote,ihp hp z z',ihq hq z z']
  | pair p q ihp ihq =>
      intro h z z'
      change queryCount p + queryCount q = 0 at h
      have hp : queryCount p = 0 := by omega
      have hq : queryCount q = 0 := by omega
      exact Prod.ext (ihp hp z z') (ihq hq z z')
  | fst p ih =>
      intro h z z'
      exact congrArg Prod.fst (ih h z z')
  | snd p ih =>
      intro h z z'
      exact congrArg Prod.snd (ih h z z')

end ReceiptGeneration.Probe
