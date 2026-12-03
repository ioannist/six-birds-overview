import AuditSurvival.Provenance.History

/-!
# Ordered provenance-ledger accumulation
-/

namespace AuditSurvival
namespace Provenance

/-- The coordinates that accumulate under compatible route composition. -/
structure LedgerBundle where
  price : PriceProfile
  sources : List SourceRef
  bridges : List BridgeRef
  audits : List AuditRef
  residuals : List ResidualRef
  nonclaims : List NonclaimRef
  history : List ProvenanceEvent
  deriving Repr, DecidableEq

namespace LedgerBundle

def empty : LedgerBundle :=
  { price := PriceProfile.zero, sources := [], bridges := [], audits := [],
    residuals := [], nonclaims := [], history := [] }

/-- Chronological combination: first `left`, then `right`. -/
def combine (left right : LedgerBundle) : LedgerBundle :=
  { price := PriceProfile.add left.price right.price,
    sources := left.sources ++ right.sources,
    bridges := left.bridges ++ right.bridges,
    audits := left.audits ++ right.audits,
    residuals := left.residuals ++ right.residuals,
    nonclaims := left.nonclaims ++ right.nonclaims,
    history := left.history ++ right.history }

@[simp] theorem combine_price (left right : LedgerBundle) :
    (combine left right).price = PriceProfile.add left.price right.price := rfl
@[simp] theorem combine_sources (left right : LedgerBundle) :
    (combine left right).sources = left.sources ++ right.sources := rfl
@[simp] theorem combine_bridges (left right : LedgerBundle) :
    (combine left right).bridges = left.bridges ++ right.bridges := rfl
@[simp] theorem combine_audits (left right : LedgerBundle) :
    (combine left right).audits = left.audits ++ right.audits := rfl
@[simp] theorem combine_residuals (left right : LedgerBundle) :
    (combine left right).residuals = left.residuals ++ right.residuals := rfl
@[simp] theorem combine_nonclaims (left right : LedgerBundle) :
    (combine left right).nonclaims = left.nonclaims ++ right.nonclaims := rfl
@[simp] theorem combine_history (left right : LedgerBundle) :
    (combine left right).history = left.history ++ right.history := rfl

@[simp] theorem combine_assoc (a b c : LedgerBundle) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a
  cases b
  cases c
  simp [combine, PriceProfile.add_assoc, List.append_assoc]

@[simp] theorem empty_left (bundle : LedgerBundle) : combine empty bundle = bundle := by
  cases bundle
  simp [combine, empty, PriceProfile.zero_add]

@[simp] theorem empty_right (bundle : LedgerBundle) : combine bundle empty = bundle := by
  cases bundle
  simp [combine, empty, PriceProfile.add_zero]

end LedgerBundle

/-- Exact ordered accumulation relation. -/
def LedgerAccumulating
    (first second combined : LedgerBundle) : Prop :=
  combined = LedgerBundle.combine first second

structure LedgerAccumulatingCertificate
    (first second combined : LedgerBundle) where
  accumulates : LedgerAccumulating first second combined

/-- Extract the provenance ledgers from a complete record. -/
def ProvenanceRecord.ledgers (record : ProvenanceRecord) : LedgerBundle :=
  { price := record.genealogy.price,
    sources := record.genealogy.sources,
    bridges := record.genealogy.bridges,
    audits := record.genealogy.audits,
    residuals := record.genealogy.residuals,
    nonclaims := record.genealogy.nonclaims,
    history := record.genealogy.history }

end Provenance
end AuditSurvival
