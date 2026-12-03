import C3.Generated.Phase1Support
namespace C3.Generated.Phase1Data
open C3.Input.FiniteData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states29 : List C2.Live := [
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨8, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨1, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨2, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨3, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨4, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨5, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨6, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .fund, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨7, 0, 0, 0⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := false, outgoing := none, incoming := none, used := .empty, stocks := ⟨12, 1, 0, 1⟩, fault := none },
  { controller := some 6, plant := some 3, forward := some 0, backward := some 0, last := some 1, requested := none, pending := none, tag := true, phase := .encode, gap := true, outgoing := none, incoming := none, used := .empty, stocks := ⟨11, 1, 0, 1⟩, fault := none }]
def fields29 : List (List Nat) := [
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0],
  [7, 4, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0]]
def nativeCodes29 : List Nat := [24921048087696, 24921048088584, 24921048089472, 24921048090360, 24921048091248, 24921048092136, 24921048093024, 24921254520168, 24921254521056, 24921254521944, 24921254522832, 24921254523720, 24921254524608, 24921254525496, 24921460963851, 24921667396323]
def actionRows29 : List Row := [
  ⟨928, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨928, .wait, 1, [⟨935, 1⟩]⟩,
  ⟨929, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨929, .wait, 1, [⟨936, 1⟩]⟩,
  ⟨930, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨930, .wait, 1, [⟨937, 1⟩]⟩,
  ⟨931, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨931, .wait, 1, [⟨938, 1⟩]⟩,
  ⟨932, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨932, .wait, 1, [⟨939, 1⟩]⟩,
  ⟨933, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨933, .wait, 1, [⟨940, 1⟩]⟩,
  ⟨934, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨934, .wait, 1, [⟨941, 1⟩]⟩,
  ⟨935, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨936, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨937, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨938, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨939, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨940, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨941, .serve, 1, [⟨942, 1⟩]⟩,
  ⟨942, .serve, 1, [⟨437, 1⟩]⟩,
  ⟨942, .wait, 1, [⟨943, 1⟩]⟩,
  ⟨943, .serve, 1, [⟨436, 1⟩]⟩]
def actionKeyCodes29 : List Nat := [1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1885, 1886]
def recoveryCode29 : List C3.Boundary.Table.Row := [
  ([7, 0, 2, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 0, 8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 5, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0]),
  ([7, 0, 2, 0, 0, 1, 1, 0, 12, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 12, 1, 0, 1, 0]),
  ([7, 0, 2, 0, 0, 1, 1, 1, 11, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0], [7, 4, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 11, 1, 0, 1, 0])]
theorem block29_length : states29.length=16 := by decide
theorem block29_fields : states29.map (fun s=>List.ofFn (C3.Input.C2.fields s))=fields29 := by decide
theorem block29_codes : fields29.map mixedCode=nativeCodes29 := by decide
theorem block29_state_codes :
    states29.map (fun s=>mixedCode (List.ofFn (C3.Input.C2.fields s)))=nativeCodes29 := by decide
theorem block29_native_codes_chain : nativeCodes29.IsChain (fun a b=>a<b) := by decide
theorem block29_faults : states29.all (fun s=>decide (s.fault=none))=true := by decide
theorem block29_bounds : states29.all (fun s=>decide (C3.Boundary.Views.InBounds (C3.Input.C2.fields s)))=true := by decide
theorem block29_actions_length : actionRows29.length=24 := by decide
theorem block29_actions_ok : actionRows29.all (rowOK 944)=true := by decide
theorem block29_actions_expected :
    actionRows29.map (fun r=>(r.state,r.move))=expectedKeysAt 928 states29 := by decide
theorem block29_action_codes :
    actionRows29.map (actionKeyCode ∘ fun r=>(r.state,r.move))=actionKeyCodes29 := by decide
theorem block29_action_codes_chain : actionKeyCodes29.IsChain (fun a b=>a<b) := by decide
theorem block29_recovery : fields29.map recoveryRow=recoveryCode29 := by decide
theorem block29_recovery_decodes :
    recoveryCode29.all (fun r=>decide (decodeRecoveryKey r.1=r.2))=true := by decide

end C3.Generated.Phase1Data
