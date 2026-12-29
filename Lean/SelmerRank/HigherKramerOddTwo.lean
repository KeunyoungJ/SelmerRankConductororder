import SelmerRank.QuarticLowDiscSolubility

/-! The local valuation of two and four at odd residue characteristic. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem kramer_odd_two_order (h₂ : (2:LocalResidue v) ≠ 0) : localNatOrder v 2 = 0 := by
  have ht : localValuation v ((2:LocalIntegers v):LocalField v) = 1 :=
    (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact h₂)
  simp [localNatOrder,ht]

theorem kramer_odd_v2 (h₂ : (2:LocalResidue v) ≠ 0) : localValuation v (2:LocalField v) = 1 := by
  have ht : localValuation v ((2:LocalIntegers v):LocalField v) = 1 :=
    (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact h₂)
  rw [show (2:LocalField v) = ((2:LocalIntegers v):LocalField v) by exact (map_ofNat (LocalIntegers v).subtype 2).symm]
  exact ht

theorem kramer_odd_v4 (h₂ : (2:LocalResidue v) ≠ 0) : localValuation v (4:LocalField v) = 1 := by
  rw [show (4:LocalField v) = 2^2 by ring,map_pow,kramer_odd_v2 v h₂,one_pow]

end SelmerRank.HigherRecord
