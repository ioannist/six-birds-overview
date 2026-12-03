import LadderCompose.PackageCoherence

namespace LadderCompose

universe u v w

/-- Pointwise sum of a finite list of same-shaped kernels. -/
def kernelListSum (Ks : List (Kernel α β)) : Kernel α β :=
  match Ks with
  | [] => zeroKernel α β
  | K :: rest => addKernel K (kernelListSum rest)

@[simp] theorem kernelListSum_nil :
    kernelListSum ([] : List (Kernel α β)) = zeroKernel α β := rfl

@[simp] theorem kernelListSum_cons (K : Kernel α β) (Ks : List (Kernel α β)) :
    kernelListSum (K :: Ks) = addKernel K (kernelListSum Ks) := rfl

/-- Kernel composition is linear over addition in its left input. -/
theorem kernelComp_left_add [Fintype β]
    (K L : Kernel α β) (M : Kernel β γ) :
    kernelComp (addKernel K L) M =
      addKernel (kernelComp K M) (kernelComp L M) := by
  classical
  funext a c
  simp [kernelComp, addKernel, add_mul, Finset.sum_add_distrib]

/-- A finite kernel sum distributes over a common downstream kernel. -/
theorem kernelListSum_map_right [Fintype β]
    (Ks : List (Kernel α β)) (M : Kernel β γ) :
    kernelListSum (Ks.map (fun K => kernelComp K M)) =
      kernelComp (kernelListSum Ks) M := by
  induction Ks with
  | nil => simp [kernelListSum]
  | cons K Ks ih =>
      simp [kernelListSum, kernelComp_left_add, ih]

/-- Finite kernel sums respect list append. -/
theorem kernelListSum_append (Ks Ls : List (Kernel α β)) :
    kernelListSum (Ks ++ Ls) =
      addKernel (kernelListSum Ks) (kernelListSum Ls) := by
  induction Ks with
  | nil =>
      funext a b
      simp [kernelListSum, addKernel, zeroKernel]
  | cons K Ks ih =>
      funext a b
      simp [kernelListSum, addKernel, ih]
      ring

/-- A finite alternating prefix of stochastic evolution segments and inserted
reconstruction projections, all represented on one common micro carrier.  The
initial segment is followed by zero or more `(projection, segment)` pairs. -/
inductive MultiRungPrefix (Z : Type u) where
  | start (A0 : Kernel Z Z)
  | extend (previous : MultiRungPrefix Z) (projection : Kernel Z Z)
      (segment : Kernel Z Z)

namespace MultiRungPrefix

variable {Z : Type u} [Fintype Z] [DecidableEq Z]

/-- One-shot prefix: compose only the evolution segments. -/
def direct : MultiRungPrefix Z → Kernel Z Z
  | .start A0 => A0
  | .extend previous _ A => kernelComp previous.direct A

/-- Fully staged prefix: insert every declared reconstruction projection. -/
def sequential : MultiRungPrefix Z → Kernel Z Z
  | .start A0 => A0
  | .extend previous Pi A => kernelComp (kernelComp previous.sequential Pi) A

/-- Local telescoping terms before the final top readout.  When a new rung is
added, all old local terms propagate through the new evolution segment and one
new insertion term is appended. -/
def localPrefixTerms : MultiRungPrefix Z → List (Kernel Z Z)
  | .start _ => []
  | .extend previous Pi A =>
      previous.localPrefixTerms.map (fun K => kernelComp K A) ++
        [kernelComp
          (kernelComp previous.sequential
            (subKernel Pi (identityKernel : Kernel Z Z))) A]

/-- Exact finite telescoping identity on the common micro carrier. -/
theorem localPrefixTerms_sum_eq_difference (T : MultiRungPrefix Z) :
    kernelListSum T.localPrefixTerms =
      subKernel T.sequential T.direct := by
  induction T with
  | start A0 =>
      funext z w
      simp [localPrefixTerms, sequential, direct, kernelListSum,
        subKernel, zeroKernel]
  | extend previous Pi A ih =>
      classical
      rw [localPrefixTerms, kernelListSum_append,
        kernelListSum_map_right, ih]
      funext z w
      simp [kernelListSum, sequential, direct, addKernel, subKernel, zeroKernel,
        kernelComp, identityKernel, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, sub_mul]

/-- One-shot route after a final readout. -/
def directRoute (T : MultiRungPrefix Z) (Q : Kernel Z Y) : Kernel Z Y :=
  kernelComp T.direct Q

/-- Fully staged route after a final readout. -/
def sequentialRoute (T : MultiRungPrefix Z) (Q : Kernel Z Y) : Kernel Z Y :=
  kernelComp T.sequential Q

/-- Signed staged-minus-direct multirung route difference. -/
def routeDifference (T : MultiRungPrefix Z) (Q : Kernel Z Y) : Kernel Z Y :=
  subKernel (T.sequentialRoute Q) (T.directRoute Q)

/-- Every local prefix term propagated through the common final readout. -/
def localRouteTerms (T : MultiRungPrefix Z) (Q : Kernel Z Y) :
    List (Kernel Z Y) :=
  T.localPrefixTerms.map (fun K => kernelComp K Q)

/-- DLC-T10A: exact finite multirung telescoping after the final readout. -/
theorem DLC_T10A_multirung_telescoping
    (T : MultiRungPrefix Z) (Q : Kernel Z Y) :
    kernelListSum (T.localRouteTerms Q) = T.routeDifference Q := by
  calc
    kernelListSum (T.localRouteTerms Q)
        = kernelComp (kernelListSum T.localPrefixTerms) Q :=
          kernelListSum_map_right T.localPrefixTerms Q
    _ = kernelComp (subKernel T.sequential T.direct) Q := by
          rw [T.localPrefixTerms_sum_eq_difference]
    _ = subKernel (kernelComp T.sequential Q) (kernelComp T.direct Q) :=
          kernelComp_left_sub T.sequential T.direct Q
    _ = T.routeDifference Q := rfl

/-- Exact three-segment/two-projection specialization used by the minimum
five-state controls. -/
def threeRung
    (A0 Pi1 A1 Pi2 A2 : Kernel Z Z) : MultiRungPrefix Z :=
  .extend (.extend (.start A0) Pi1 A1) Pi2 A2

/-- Closed two-term form of the three-rung telescoping identity. -/
theorem threeRung_telescoping_closed_form
    (A0 Pi1 A1 Pi2 A2 : Kernel Z Z) (Q : Kernel Z Y) :
    (threeRung A0 Pi1 A1 Pi2 A2).routeDifference Q =
      addKernel
        (kernelComp
          (kernelComp
            (kernelComp A0
              (subKernel Pi1 (identityKernel : Kernel Z Z))) A1)
          (kernelComp A2 Q))
        (kernelComp
          (kernelComp
            (kernelComp
              (kernelComp (kernelComp A0 Pi1) A1)
              (subKernel Pi2 (identityKernel : Kernel Z Z))) A2) Q) := by
  classical
  rw [← DLC_T10A_multirung_telescoping]
  simp only [threeRung, localRouteTerms, localPrefixTerms, sequential, List.map,
    List.nil_append, List.singleton_append, kernelListSum_cons, kernelListSum_nil,
    kernelComp_assoc]
  funext z y
  simp [addKernel, zeroKernel]

end MultiRungPrefix

/-- Rung-by-rung product bounds.  Each entry carries the already-proved local
Phase-3 estimate `term <= PM * L`; the inductive relation aligns those entries
with the exact telescoping term list. -/
inductive LocalProductBounds [Fintype Y] :
    List (Kernel Z Y) → List (Rat × Rat) → Prop
  | nil : LocalProductBounds [] []
  | cons {K : Kernel Z Y} {Ks : List (Kernel Z Y)}
      {p ell : Rat} {bounds : List (Rat × Rat)}
      (head : RowTVBound K (p * ell))
      (tail : LocalProductBounds Ks bounds) :
      LocalProductBounds (K :: Ks) ((p, ell) :: bounds)

/-- Structural data for local insertion terms on a common fine carrier.
Unlike `LocalProductBounds`, each head records the balanced arriving error,
its size, and the suffix fiber diameter. Finite transport completeness is
kept explicit until it is proved generically. -/
inductive LocalRungWitnesses (Z : Type u) (X Y : Type v)
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X] :
    List (Kernel Z Y) → List (Rat × Rat) → Prop
  | nil : LocalRungWitnesses Z X Y [] []
  | cons {term : Kernel Z Y} {terms : List (Kernel Z Y)}
      {p ell : Rat} {bounds : List (Rat × Rat)}
      (f : ReachedLens Z X) (E : Kernel Z Z) (R : Kernel Z Y)
      (term_eq : term = kernelComp E R)
      (balanced : ∀ z, BlockBalanced f (E z))
      (misfit : RowTVBound E p)
      (diameter : FiberDiameterBound f R ell)
      (complete : TransportComplete f)
      (ell_nonnegative : 0 ≤ ell)
      (tail : LocalRungWitnesses Z X Y terms bounds) :
      LocalRungWitnesses Z X Y (term :: terms) ((p, ell) :: bounds)

/-- Rung data with no transport field. The finite construction in
`FiniteTransport` supplies that proof for every lens. -/
inductive LocalRungData (Z : Type u) (X Y : Type v)
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X] :
    List (Kernel Z Y) → List (Rat × Rat) → Prop
  | nil : LocalRungData Z X Y [] []
  | cons {term : Kernel Z Y} {terms : List (Kernel Z Y)}
      {p ell : Rat} {bounds : List (Rat × Rat)}
      (f : ReachedLens Z X) (E : Kernel Z Z) (R : Kernel Z Y)
      (term_eq : term = kernelComp E R)
      (balanced : ∀ z, BlockBalanced f (E z))
      (misfit : RowTVBound E p)
      (diameter : FiberDiameterBound f R ell)
      (ell_nonnegative : 0 ≤ ell)
      (tail : LocalRungData Z X Y terms bounds) :
      LocalRungData Z X Y (term :: terms) ((p, ell) :: bounds)

/-- Build one rung entry directly from its prototype-error kernel and
downstream suffix diameter. Block balance follows from the tower and lift. -/
theorem LocalRungData.cons_of_prototype
    {Z : Type u} {X Y : Type v} {W : Type w}
    [Fintype Z] [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq Z] [DecidableEq X] [DecidableEq W]
    {term : Kernel Z Y} {terms : List (Kernel Z Y)}
    {p ell : Rat} {bounds : List (Rat × Rat)}
    (T : ReachedTower Z X W) (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) (R : Kernel Z Y)
    (hterm : term = kernelComp (T.prototypeErrorKernel A Uf) R)
    (hPM : T.PrototypeMisfitBound A Uf p)
    (hdiam : FiberDiameterBound T.fine R ell)
    (hell : 0 ≤ ell)
    (tail : LocalRungData Z X Y terms bounds) :
    LocalRungData Z X Y (term :: terms) ((p, ell) :: bounds) :=
  .cons T.fine (T.prototypeErrorKernel A Uf) R hterm
    (T.prototypeError_blockBalanced A Uf) hPM hdiam hell tail

/-- The within-fiber product coupling supplies every missing rung transport. -/
theorem localRungWitnesses_of_data
    {Z : Type u} {X Y : Type v}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalRungData Z X Y terms bounds) :
    LocalRungWitnesses Z X Y terms bounds := by
  induction h with
  | nil => exact .nil
  | @cons term terms p ell bounds f E R heq hbal hpm hdiam hell tail ih =>
      exact .cons f E R heq hbal hpm hdiam
        (FiniteFiberTransport.transportComplete f) hell ih

/-- Structural rung data construct the per-term product receipts. -/
theorem localProductBounds_of_rungWitnesses
    {Z : Type u} {X Y : Type v}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalRungWitnesses Z X Y terms bounds) :
    LocalProductBounds terms bounds := by
  induction h with
  | nil => exact .nil
  | @cons term terms p ell bounds f E R heq hbal hpm hdiam hcomplete hell tail ih =>
      apply LocalProductBounds.cons
      · intro z
        have hop := fiberDiameter_implies_blockBalancedOperator
          f R ell hell hcomplete hdiam (E z) (hbal z)
        rw [heq]
        exact le_trans hop (mul_le_mul_of_nonneg_right (hpm z) hell)
      · exact ih

/-- Additive multirung PM-times-L budget. -/
def localProductBudget : List (Rat × Rat) → Rat
  | [] => 0
  | (p, ell) :: rest => p * ell + localProductBudget rest

/-- Rowwise triangle budget of the exact local terms. -/
def localTVBudgetAt [Fintype Y]
    (terms : List (Kernel Z Y)) (z : Z) : Rat :=
  match terms with
  | [] => 0
  | K :: rest => tv (K z) + localTVBudgetAt rest z

/-- Rowwise cancellation gap: local TV mass minus TV of the signed sum. -/
def cancellationGapAt [Fintype Y]
    (terms : List (Kernel Z Y)) (z : Z) : Rat :=
  localTVBudgetAt terms z - tv ((kernelListSum terms) z)

/-- Finite triangle inequality for an arbitrary term list. -/
theorem kernelListSum_tv_le_localBudget [Fintype Y]
    (terms : List (Kernel Z Y)) (z : Z) :
    tv ((kernelListSum terms) z) ≤ localTVBudgetAt terms z := by
  induction terms with
  | nil =>
      show tv (zeroRow Y) ≤ 0
      rw [tv_zero]
  | cons K rest ih =>
      exact le_trans (tv_add_le (K z) ((kernelListSum rest) z))
        (add_le_add (le_refl (tv (K z))) ih)

/-- Cancellation is never negative; strict positivity records genuine
cross-rung cancellation rather than accumulated local error. -/
theorem cancellationGapAt_nonnegative [Fintype Y]
    (terms : List (Kernel Z Y)) (z : Z) :
    0 ≤ cancellationGapAt terms z := by
  unfold cancellationGapAt
  exact sub_nonneg.mpr (kernelListSum_tv_le_localBudget terms z)

/-- Local Phase-3 product bounds add over the finite term list. -/
theorem localProductBounds_sum [Fintype Y]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalProductBounds terms bounds) :
    RowTVBound (kernelListSum terms) (localProductBudget bounds) := by
  induction h with
  | nil =>
      intro z
      show tv (zeroRow Y) ≤ 0
      rw [tv_zero]
  | @cons K Ks p ell bounds hK hrest ih =>
      intro z
      exact le_trans (tv_add_le (K z) ((kernelListSum Ks) z))
        (add_le_add (hK z) (ih z))

namespace MultiRungPrefix

variable {Z : Type u} [Fintype Z] [DecidableEq Z]

/-- DLC-T10B: exact telescoping plus additive accumulation of the rung-local
`PM_j * L_j` receipts. -/
theorem DLC_T10B_multirung_accumulation [Fintype Y]
    (T : MultiRungPrefix Z) (Q : Kernel Z Y)
    (bounds : List (Rat × Rat))
    (hlocal : LocalProductBounds (T.localRouteTerms Q) bounds) :
    RowTVBound (T.routeDifference Q) (localProductBudget bounds) := by
  rw [← T.DLC_T10A_multirung_telescoping Q]
  exact localProductBounds_sum hlocal

/-- Stable combined Phase-6 release theorem. -/
theorem DLC_T10_multirung_telescoping_and_accumulation [Fintype Y]
    (T : MultiRungPrefix Z) (Q : Kernel Z Y)
    (bounds : List (Rat × Rat))
    (hlocal : LocalProductBounds (T.localRouteTerms Q) bounds) :
    kernelListSum (T.localRouteTerms Q) = T.routeDifference Q ∧
    RowTVBound (T.routeDifference Q) (localProductBudget bounds) ∧
    (∀ z, 0 ≤ cancellationGapAt (T.localRouteTerms Q) z) :=
  ⟨T.DLC_T10A_multirung_telescoping Q,
   T.DLC_T10B_multirung_accumulation Q bounds hlocal,
   fun z => cancellationGapAt_nonnegative (T.localRouteTerms Q) z⟩

/-- Accumulation from factorized rung errors and suffix diameter data.
The finite transport-completeness premise remains explicit in each rung. -/
theorem DLC_T10_multirung_accumulation_of_rungWitnesses
    {X : Type v} [Fintype X] [DecidableEq X]
    [Fintype Y]
    (T : MultiRungPrefix Z) (Q : Kernel Z Y)
    (bounds : List (Rat × Rat))
    (h : LocalRungWitnesses Z X Y (T.localRouteTerms Q) bounds) :
    kernelListSum (T.localRouteTerms Q) = T.routeDifference Q ∧
    RowTVBound (T.routeDifference Q) (localProductBudget bounds) ∧
    (∀ z, 0 ≤ cancellationGapAt (T.localRouteTerms Q) z) :=
  T.DLC_T10_multirung_telescoping_and_accumulation Q bounds
    (localProductBounds_of_rungWitnesses h)

/-- The multirung release conclusion from balanced arriving errors, their
misfit bounds, and suffix diameters alone. -/
theorem DLC_T10_multirung_accumulation_of_rungData
    {X : Type v} [Fintype X] [DecidableEq X]
    [Fintype Y]
    (T : MultiRungPrefix Z) (Q : Kernel Z Y)
    (bounds : List (Rat × Rat))
    (h : LocalRungData Z X Y (T.localRouteTerms Q) bounds) :
    kernelListSum (T.localRouteTerms Q) = T.routeDifference Q ∧
    RowTVBound (T.routeDifference Q) (localProductBudget bounds) ∧
    (∀ z, 0 ≤ cancellationGapAt (T.localRouteTerms Q) z) :=
  T.DLC_T10_multirung_accumulation_of_rungWitnesses Q bounds
    (localRungWitnesses_of_data h)

end MultiRungPrefix

end LadderCompose

namespace LadderCompose

/-- Slack introduced by replacing the exact local term TVs by their local
`PM_j * L_j` product bounds. -/
def localExposureSlackAt [Fintype Y]
    (terms : List (Kernel Z Y)) (bounds : List (Rat × Rat)) (z : Z) : Rat :=
  localProductBudget bounds - localTVBudgetAt terms z

/-- Total difference between the additive product budget and the actual global
multirung route defect at one incoming row. -/
def totalAccumulationSlackAt [Fintype Y]
    (terms : List (Kernel Z Y)) (bounds : List (Rat × Rat)) (z : Z) : Rat :=
  localProductBudget bounds - tv ((kernelListSum terms) z)

/-- Rung-local product certificates bound the exact rowwise local-term budget. -/
theorem localTVBudgetAt_le_productBudget [Fintype Y]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalProductBounds terms bounds) (z : Z) :
    localTVBudgetAt terms z ≤ localProductBudget bounds := by
  induction h with
  | nil => simp [localTVBudgetAt, localProductBudget]
  | @cons K Ks p ell bounds hK hrest ih =>
      exact add_le_add (hK z) ih

/-- Local exposure slack is nonnegative whenever every exact insertion term has
its declared Phase-3 product certificate. -/
theorem localExposureSlackAt_nonnegative [Fintype Y]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalProductBounds terms bounds) (z : Z) :
    0 ≤ localExposureSlackAt terms bounds z := by
  exact sub_nonneg.mpr (localTVBudgetAt_le_productBudget h z)

/-- Exact slack normal form.  Global looseness has two and only two additive
sources: local product-bound slack and signed cancellation between rungs. -/
theorem totalAccumulationSlackAt_decomposition [Fintype Y]
    (terms : List (Kernel Z Y)) (bounds : List (Rat × Rat)) (z : Z) :
    totalAccumulationSlackAt terms bounds z =
      localExposureSlackAt terms bounds z + cancellationGapAt terms z := by
  unfold totalAccumulationSlackAt localExposureSlackAt cancellationGapAt
  ring

/-- The total multirung accumulation slack is nonnegative. -/
theorem totalAccumulationSlackAt_nonnegative [Fintype Y]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalProductBounds terms bounds) (z : Z) :
    0 ≤ totalAccumulationSlackAt terms bounds z := by
  apply sub_nonneg.mpr
  exact le_trans (kernelListSum_tv_le_localBudget terms z)
    (localTVBudgetAt_le_productBudget h z)

/-- DLC-T10C: complete rowwise receipt for the additive bound. -/
theorem DLC_T10C_multirung_slack_normal_form [Fintype Y]
    {terms : List (Kernel Z Y)} {bounds : List (Rat × Rat)}
    (h : LocalProductBounds terms bounds) (z : Z) :
    0 ≤ localExposureSlackAt terms bounds z ∧
    0 ≤ cancellationGapAt terms z ∧
    totalAccumulationSlackAt terms bounds z =
      localExposureSlackAt terms bounds z + cancellationGapAt terms z ∧
    0 ≤ totalAccumulationSlackAt terms bounds z :=
  ⟨localExposureSlackAt_nonnegative h z,
   cancellationGapAt_nonnegative terms z,
   totalAccumulationSlackAt_decomposition terms bounds z,
   totalAccumulationSlackAt_nonnegative h z⟩

end LadderCompose
