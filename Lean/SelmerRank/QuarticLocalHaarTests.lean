import SelmerRank.QuarticLocalHaarPushforward
import SelmerRank.QuarticHaarEulerProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- The finite-place formula for an arbitrary measurable real test of
the invariant pair, including signed record tests. -/
theorem quarticLocalHaar_test (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (g : (Fin 2→LocalField v)→ℝ) (hg : Measurable g) :
    (∫ x,quarticVectorPlaceWeight v A x*g (quarticLocalVectorPair v x) ∂localVectorHaar v 5)=
      quarticLocalPushforwardFactor v*
        ∫ p in quarticLocalInvariantBase v (contentAt A v).toNat,g p ∂localFieldVectorHaar v 2 := by
  let μ := localVectorHaar v 5
  let w := quarticMeasurablePlaceWeight v A
  let π := quarticLocalVectorPair v
  have he : (∫ x,quarticVectorPlaceWeight v A x*g (π x) ∂μ)=∫ x,w x*g (π x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [quarticMeasurablePlaceWeight_ae v A] with x hx
    exact congrArg (·*g (π x)) hx.symm
  rw [he]
  have hm := (quarticMeasurablePlaceWeight_measurable v A).ennreal_ofReal
  have hn : ∀ᵐ x ∂μ,ENNReal.ofReal (w x)<⊤ :=
    Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  have hw := integral_withDensity_eq_integral_toReal_smul hm hn (g ∘ π)
  have hw' : (∫ x,g (π x) ∂μ.withDensity (fun x=>ENNReal.ofReal (w x)))=
      ∫ x,w x*g (π x) ∂μ := by
    refine (show (∫ x,g (π x) ∂μ.withDensity (fun x=>ENNReal.ofReal (w x)))=∫ x,
        (ENNReal.ofReal (w x)).toReal • g (π x) ∂μ from hw).trans ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x=>by
      change (ENNReal.ofReal (w x)).toReal • g (π x)=w x*g (π x)
      rw [ENNReal.toReal_ofReal (show 0≤w x from (quarticMeasurablePlaceWeight_mem_Icc v A x).1),smul_eq_mul]
  rw [←hw']
  rw [←integral_map (quarticLocalVectorPair_continuous v).measurable.aemeasurable hg.aestronglyMeasurable]
  rw [quarticLocalHaar_pushforward v A hI hM,integral_smul_measure,
    ENNReal.toReal_ofReal (quarticLocalPushforwardFactor_pos v).le,smul_eq_mul]

omit v in
theorem quarticLocalHaar_test_product {ι : Type} [Fintype ι]
    (v : ι→FinitePrime K) (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (g : ∀ i,(Fin 2→LocalField (v i))→ℝ) (hg : ∀ i,Measurable (g i)) :
    (∫ x : ∀ i,Fin 5→LocalIntegers (v i),
        ∏ i,quarticVectorPlaceWeight (v i) A (x i)*g i (quarticLocalVectorPair (v i) (x i))
        ∂Measure.pi (fun i=>localVectorHaar (v i) 5)) =
      (∏ i,quarticLocalPushforwardFactor (v i))*
        ∏ i,∫ p in quarticLocalInvariantBase (v i) (contentAt A (v i)).toNat,g i p ∂localFieldVectorHaar (v i) 2 := by
  let F (i : ι) (x : Fin 5→LocalIntegers (v i)) :=
    quarticVectorPlaceWeight (v i) A x*g i (quarticLocalVectorPair (v i) x)
  change (∫ x : ∀ i,Fin 5→LocalIntegers (v i),∏ i,F i (x i)
    ∂Measure.pi (fun i=>localVectorHaar (v i) 5))=_
  rw [integral_fintype_prod_eq_prod (μ:=fun i=>localVectorHaar (v i) 5) F,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _=>quarticLocalHaar_test (v i) A hI hM (g i) (hg i))

end SelmerRank
