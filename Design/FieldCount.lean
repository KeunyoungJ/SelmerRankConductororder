import Statements.ClassGroupsAndFields
import SelmerRank.FieldCount

/-! Type comparison for the pinned Alpöge et al. statement.
The upstream proof is deliberately a parameter of this test. -/

set_option autoImplicit false
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem fieldCount_of_statement (h : ClassGroupsAndFields.Statement) :
    SelmerRank.FieldCountInput fiveExponentialsConstant := by
  exact h.1.1

#print axioms fieldCount_of_statement
