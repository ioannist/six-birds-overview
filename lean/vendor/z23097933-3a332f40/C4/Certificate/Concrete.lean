import C4.Generated.Phase5Data
namespace C4.Certificate.Concrete
open C4.Generated.Phase5Data C4.Certificate

/-- The real source evidence, not an arbitrary positive status vector. -/
def instance0 := assemble reciprocal0
def instance1 := assemble reciprocal1
def suppliedInstance := assemble supplied

theorem C4_T7_actual_mutual_ontogenesis0 : FinalFacts reciprocal0 :=
 C4_T7_mutual_ontogenesis reciprocal0 C4_T7_reciprocal_gate0

theorem C4_T7_actual_mutual_ontogenesis1 : FinalFacts reciprocal1 :=
 C4_T7_mutual_ontogenesis reciprocal1 C4_T7_reciprocal_gate1

theorem C4_T7_actual_stocked_control :
 (∀ b a:Fin 2,exchange supplied.final [b.val,a.val]=some [b.val,a.val]) ∧
 ¬ ReciprocalLinks supplied.initial supplied.final :=
 C4_T7_stocked_endpoint supplied C4_T7_supplied_common C4_T7_supplied_links

theorem C4_T7_actual_old_domain0 : ∀ b:Fin 2,exchange reciprocal0.final [b.val,0]=some [b.val,0] := C4_T7_old_domain_square reciprocal0 C4_T7_reciprocal_gate0
theorem C4_T7_actual_old_domain1 : ∀ b:Fin 2,exchange reciprocal1.final [b.val,0]=some [b.val,0] := C4_T7_old_domain_square reciprocal1 C4_T7_reciprocal_gate1

/-- A different origin cannot be erased by an equal active code pair. -/
theorem C4_T7_equal_endpoints_do_not_imply_reciprocal_origin :
 supplied.final.control.activeA=reciprocal1.final.control.activeA ∧
 supplied.final.control.activeB=reciprocal1.final.control.activeB ∧
 ReciprocalLinks reciprocal1.initial reciprocal1.final ∧
 ¬ ReciprocalLinks supplied.initial supplied.final := by
 exact ⟨C4_T7_actual_endpoint_comparison.1,C4_T7_actual_endpoint_comparison.2.1,
 C4_T7_reciprocal_links1,(C4_T7_stocked_endpoint supplied C4_T7_supplied_common C4_T7_supplied_links).2⟩
end C4.Certificate.Concrete
