import SelmerRank.QuarticRecordPlaceWeight
import SelmerRank.QuarticNormalizedTwistedLattice
import SelmerRank.RepresentationTwistedHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticWeightExceptionalPlaces (a : IntegralContent K) : Finset (FinitePrime K) :=
  (smallPrimes_finite K 6).toFinset∪(eventually_cofinite.mp (contentAt_cofinite a)).toFinset

theorem quarticWeightExceptionalPlaces_outside (a : IntegralContent K) (v : FinitePrime K)
    (hv : v∉quarticWeightExceptionalPlaces a) : v∉smallPrimes K 6 ∧ contentAt a v=0 := by
  constructor
  · intro h
    exact hv (Finset.mem_union_left _ ((smallPrimes_finite K 6).mem_toFinset.mpr h))
  · by_contra h
    exact hv (Finset.mem_union_right _ ((eventually_cofinite.mp (contentAt_cofinite a)).mem_toFinset.mpr h))

def quarticRecordPlaceWeight (a : IntegralContent K) (x : AdelicVectors K 5) (v : FinitePrime K) : ℝ :=
  quarticVectorPlaceWeight v a (x v)

theorem quarticRecordPlaceWeight_abs (a : IntegralContent K) (x : AdelicVectors K 5) (v : FinitePrime K) :
    |quarticRecordPlaceWeight a x v|≤1 := by
  have h := quarticPlaceWeight_mem_Icc v (contentAt a v) (quarticLocalVectorModel v (x v))
  change 0≤quarticRecordPlaceWeight a x v ∧ quarticRecordPlaceWeight a x v≤1 at h
  rw [abs_of_nonneg h.1]
  exact h.2

def quarticFullVectorWeight (a : IntegralContent K) (x : AdelicVectors K 5) : ℝ :=
  ∏ᶠ v : FinitePrime K,quarticRecordPlaceWeight a x v


end SelmerRank
