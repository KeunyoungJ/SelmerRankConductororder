import SelmerRank.QuarticVectorWeights
import SelmerRank.QuarticNormalizedTwistedLattice
import SelmerRank.RepresentationTwistedHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticRecordPrimeSet (a : IntegralContent K) :=
  {S : Finset (FinitePrime K) // quarticWeightExceptionalPlaces a ⊆ S}

def quarticDefaultRecordPrimeSet (a : IntegralContent K) : QuarticRecordPrimeSet a :=
  ⟨quarticWeightExceptionalPlaces a, fun _ h => h⟩

theorem quarticFullVectorWeight_eq_active (a : IntegralContent K) (x : AdelicVectors K 5)
    (hnz : ∀ v,quarticDeltaStarData.eval (x v)≠0)
    (hfin : {v : FinitePrime K | x v∈quarticDeltaStarData.deepRegion v 2}.Finite)
    (S : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    quarticFullVectorWeight a x=
      ∏ v ∈ S.val ∪ quarticDeltaStarData.activePrimes S.val x, quarticRecordPlaceWeight a x v := by
  unfold quarticFullVectorWeight
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hout
  have hs : v∉S.val := fun h=>hout (Finset.mem_union_left _ h)
  have hd : x v∉quarticDeltaStarData.deepRegion v 2 := by
    intro h
    exact hout (Finset.mem_union_right _ ((quarticDeltaStarData.activePrimes_mem _ x hfin v).mpr ⟨h,hs⟩))
  obtain ⟨hsmall,hcontent⟩ := quarticWeightExceptionalPlaces_outside a v (fun h => hs (S.property h))
  have hν : localNatOrder v (quarticDeltaStarData.eval (x v))≤1 := by
    by_contra! h
    apply hd
    exact (localResidueIdeal_iff v 2 _).mpr (.inr h)
  exact hv (quarticVectorPlaceWeight_good v a hsmall hcontent (x v) (hnz v) hν)


end SelmerRank
