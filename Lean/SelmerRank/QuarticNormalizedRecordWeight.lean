import SelmerRank.QuarticActualRecordWeight
import SelmerRank.QuarticAdelicPlaceWeight
import SelmerRank.QuarticNormalizedTwistedLattice
import SelmerRank.RepresentationTwistedHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The transported product uses precisely the place weight of the
actual normalized rational lattice point. -/
theorem quarticFullVectorWeight_normalized (a : IntegralContent K) (q : QuarticAdelicClass K)
    (f : {f : BinaryQuartic K // quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f)}) :
    quarticFullVectorWeight a ((twistedVectorEquiv (quarticNormalizedVectorChange q)).symm
      (twistedDiagonal (quarticNormalizedVectorChange q) (quarticNormalizedTwistedEquiv q f)))=
      quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel f.val) := by
  unfold quarticFullVectorWeight quarticAdelicPlaceWeight
  apply finprod_congr
  intro v
  unfold quarticRecordPlaceWeight quarticVectorPlaceWeight
  congr 1
  have he : ∀ g h : BinaryQuartic (LocalField v), g.coeffs=h.coeffs→g=h := by
    intro g h he
    rw [←BinaryQuartic.ofCoeffs_coeffs g,←BinaryQuartic.ofCoeffs_coeffs h,he]
  apply he
  rw [quarticLocalVectorModel,BinaryQuartic.coeffs_ofCoeffs,quarticNormalizedBeta_coeffs]
  rfl

end SelmerRank
