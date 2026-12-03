import AuditSurvival.Basic

universe uSource uMiddle uTarget

namespace AuditSurvival

inductive PackageCoordinate where
  | carrier | kernel | lens | lift | horizon | sourceDomain | supportPolicy
  | currentEvents | futureEvents | continuations | topObserver | selector
  | fallback | candidateFamily | projectionPlacement | finalLift
  | sourceLedger | budgetLedger | bridgeLedger | auditLedger | residualLedger
  | nonclaims | history | realizerRoles | authorization | maintenance
  deriving Repr, DecidableEq

inductive TransformationKind where
  | tr_abstract_monoid_isomorphism
  | tr_append_only_history
  | tr_attribution_refinement
  | tr_carrier_mismatch_comparison
  | tr_certificate_field_erasure
  | tr_closed_class_preserving
  | tr_compilation
  | tr_congruence_strengthen
  | tr_conjugacy
  | tr_current_event_enrichment
  | tr_current_view_projection
  | tr_deterministic_observation
  | tr_deterministic_postprocess
  | tr_directed_refinement_limit
  | tr_endpoint_projection
  | tr_final_lift_change
  | tr_future_closure_adapter
  | tr_future_event_enrichment
  | tr_future_sufficient_abstraction
  | tr_generator_catalog_enlargement
  | tr_generator_presentation_conjugacy
  | tr_hard_support_change
  | tr_horizon_iteration
  | tr_intermediate_lens_refinement
  | tr_join_formation
  | tr_kernel_perturbation
  | tr_label_forgetting
  | tr_lumpability_bisimulation_adapter
  | tr_macro_trace_adapter
  | tr_maintenance_change
  | tr_monotone_package_extension
  | tr_multirung_composition
  | tr_nonsurjective_semiconjugacy
  | tr_notion_comparison
  | tr_observer_occupancy_change
  | tr_parameter_change
  | tr_parent_refinement
  | tr_peer_transport
  | tr_profile_transport
  | tr_projection_placement_change
  | tr_raw_status_change
  | tr_realization_change
  | tr_realization_coordinate_change
  | tr_receipted_composition
  | tr_recognition_presentation_transport
  | tr_recomputed_lens_change
  | tr_record_rewrite
  | tr_residual_scope_change
  | tr_same_level_self_audit
  | tr_scope_preserving_isomorphism
  | tr_source_domain_restriction
  | tr_source_preserving_presentation
  | tr_source_tag_change
  | tr_stable_closure
  | tr_stationary_selector_change
  | tr_strict_quotient
  | tr_support_graph_preserving
  | tr_support_restriction
  | tr_surjective_semiconjugacy
  | tr_tolerance_exactification
  | tr_top_observer_postprocess
  | tr_two_kernel_perturbation
  | tr_typed_transmission
  | tr_unrestricted_positive_mixing
  | tr_zero_mechanism_change
  deriving Repr, DecidableEq

/-- Registry-facing metadata for a transformation. -/
structure TransformContract where
  transformId : TransformId
  kind : TransformationKind
  sourceKind : String
  targetKind : String
  changedCoordinates : List PackageCoordinate
  contract : String
  deriving Repr

/-- A transformation is typed by its source and target package carriers. -/
structure TransformSpec (Source : Type uSource) (Target : Type uTarget) where
  metadata : TransformContract
  run : Source → Target

namespace TransformSpec

/-- Identity transformation, with an explicit registry contract. -/
def identity
    {Package : Type uSource}
    (transformId : TransformId)
    (packageKind : String) : TransformSpec Package Package where
  metadata := {
    transformId := transformId
    kind := .tr_scope_preserving_isomorphism
    sourceKind := packageKind
    targetKind := packageKind
    changedCoordinates := []
    contract := "identity transformation"
  }
  run := id

/-- Chronological composition: first `first`, then `second`. -/
def «then»
    {A : Type uSource} {B : Type uMiddle} {C : Type uTarget}
    (first : TransformSpec A B)
    (second : TransformSpec B C) : TransformSpec A C where
  metadata := {
    transformId := first.metadata.transformId ++ ";" ++ second.metadata.transformId
    kind := second.metadata.kind
    sourceKind := first.metadata.sourceKind
    targetKind := second.metadata.targetKind
    changedCoordinates :=
      first.metadata.changedCoordinates ++ second.metadata.changedCoordinates
    contract := first.metadata.contract ++ " THEN " ++ second.metadata.contract
  }
  run := fun a => second.run (first.run a)

@[simp] theorem identity_run
    {Package : Type uSource}
    (transformId : TransformId)
    (packageKind : String)
    (x : Package) :
    (identity transformId packageKind).run x = x := rfl

@[simp] theorem then_run
    {A : Type uSource} {B : Type uMiddle} {C : Type uTarget}
    (first : TransformSpec A B)
    (second : TransformSpec B C)
    (x : A) :
    (first.«then» second).run x = second.run (first.run x) := rfl

end TransformSpec

end AuditSurvival
