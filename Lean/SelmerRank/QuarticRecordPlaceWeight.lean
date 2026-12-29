import SelmerRank.QuarticPlaceUniformPrecision
import SelmerRank.QuarticGoodPlaceWeight
import SelmerRank.SelectedRecordPrecision

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticLocalVectorModel (x : Fin 5→LocalIntegers v) : BinaryQuartic (LocalField v) :=
  BinaryQuartic.ofCoeffs ((LocalIntegers v).subtype ∘ x)

theorem quarticLocalVectorModel_integral (x : Fin 5→LocalIntegers v) :
    (quarticLocalVectorModel v x).IsLocalIntegral v := by
  apply (quarticIntegral_iff_coeffs v _).mpr
  rw [quarticLocalVectorModel,BinaryQuartic.coeffs_ofCoeffs]
  exact fun i=>(x i).property

theorem quarticLocalVectorModel_integralLift (x : Fin 5→LocalIntegers v)
    (hx : (quarticLocalVectorModel v x).IsLocalIntegral v) :
    (quarticLocalVectorModel v x).integralLift v hx=BinaryQuartic.ofCoeffs x := by
  apply BinaryQuartic.eq_of_coeff_eq <;> apply Subtype.ext <;> rfl

theorem quarticLocalVectorModel_deltaStar (x : Fin 5→LocalIntegers v)
    (hx : (quarticLocalVectorModel v x).IsLocalIntegral v) :
    quarticDeltaStarData.eval x=314928*((quarticLocalVectorModel v x).integralLift v hx).discInvariant := by
  rw [quarticDeltaStarData_eval,quarticLocalVectorModel_integralLift]

theorem quarticLocalVectorModel_disc_ne_zero (x : Fin 5→LocalIntegers v)
    (hx : quarticDeltaStarData.eval x≠0) : (quarticLocalVectorModel v x).discInvariant≠0 := by
  intro h
  let hi := quarticLocalVectorModel_integral v x
  have hz : ((quarticLocalVectorModel v x).integralLift v hi).discInvariant=0 := by
    apply Subtype.ext
    change ((((quarticLocalVectorModel v x).integralLift v hi).discInvariant:LocalIntegers v):LocalField v)=0
    rwa [BinaryQuartic.integralLift_discInvariant]
  exact hx (by rw [quarticLocalVectorModel_deltaStar v x hi,hz,mul_zero])

theorem quarticLocalVectorModel_scaled_order (x : Fin 5→LocalIntegers v)
    (hx : (quarticLocalVectorModel v x).IsLocalIntegral v)
    (hd : (quarticLocalVectorModel v x).discInvariant≠0) :
    localNatOrder v (quarticDeltaStarData.eval x)=
      localNatOrder v 314928+localNatOrder v ((quarticLocalVectorModel v x).integralLift v hx).discInvariant := by
  have hn : ((quarticLocalVectorModel v x).integralLift v hx).discInvariant≠0 := by
    intro h
    exact hd (by rw [←BinaryQuartic.integralLift_discInvariant v _ hx,h,ZeroMemClass.coe_zero])
  have hconst : (314928:LocalIntegers v)≠0 := localNatCast_ne_zero v (by decide : (314928:ℕ)≠0)
  rw [quarticLocalVectorModel_deltaStar v x hx]
  exact localNatOrder_mul_of_ne_zero v 314928 _ hconst hn

def quarticVectorPlaceWeight (a : IntegralContent K) (x : Fin 5→LocalIntegers v) : ℝ :=
  quarticPlaceWeight v (contentAt a v) (quarticLocalVectorModel v x)

theorem quarticPlaceWeight_mem_Icc (c : ℤ) (f : BinaryQuartic (LocalField v)) :
    quarticPlaceWeight v c f∈Set.Icc (0:ℝ) 1 := by
  unfold quarticPlaceWeight
  split_ifs
  · constructor
    · positivity
    · by_cases h : Nat.card (LocalQuarticAdmissible v f)=0
      · simp [h]
      · have hcard : 1≤(Nat.card (LocalQuarticAdmissible v f):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
        exact (div_le_one (by positivity)).mpr hcard
  · exact ⟨le_rfl,zero_le_one⟩

theorem quarticVectorPlaceWeight_good (a : IntegralContent K) (hv : v∉smallPrimes K 6)
    (ha : contentAt a v=0) (x : Fin 5→LocalIntegers v) (hx : quarticDeltaStarData.eval x≠0)
    (hν : localNatOrder v (quarticDeltaStarData.eval x)≤1) :
    quarticVectorPlaceWeight v a x=1 := by
  let hi := quarticLocalVectorModel_integral v x
  have hd := quarticLocalVectorModel_disc_ne_zero v x hx
  have ho := quarticLocalVectorModel_scaled_order v x hi hd
  exact quarticPlaceWeight_good_low_disc v a hv ha _ hi hd (by omega)

omit v in
theorem quarticVectorPlaceWeight_scaled_precision (a : IntegralContent K) :
    ∃ C : ℕ,0<C ∧ ∀ (w : FinitePrime K) (x y : Fin 5→LocalIntegers w),
      quarticDeltaStarData.eval x≠0→∀ j : ℕ,
      C*(1+localNatOrder w (quarticDeltaStarData.eval x))≤j→localVectorCongruent w x y j→
      quarticDeltaStarData.eval y≠0 ∧
        localNatOrder w (quarticDeltaStarData.eval y)=localNatOrder w (quarticDeltaStarData.eval x) ∧
        quarticVectorPlaceWeight w a x=quarticVectorPlaceWeight w a y := by
  obtain ⟨C,hC,hprec⟩ := quarticPlaceWeight_uniform_precision a
  refine ⟨C,hC,?_⟩
  intro w x y hx j hj he
  let f := quarticLocalVectorModel w x
  let g := quarticLocalVectorModel w y
  have hf : f.IsLocalIntegral w := quarticLocalVectorModel_integral w x
  have hg : g.IsLocalIntegral w := quarticLocalVectorModel_integral w y
  have hd : f.discInvariant≠0 := quarticLocalVectorModel_disc_ne_zero w x hx
  have hox := quarticLocalVectorModel_scaled_order w x hf hd
  change localNatOrder w (quarticDeltaStarData.eval x)=localNatOrder w 314928+
    localNatOrder w (f.integralLift w hf).discInvariant at hox
  have hj' : C*(1+localNatOrder w (f.integralLift w hf).discInvariant)≤j :=
    (Nat.mul_le_mul_left C (by rw [hox]; omega)).trans hj
  have hc : f.LocalCongruent w g j := by
    intro i
    change localValuation w ((quarticLocalVectorModel w x).coeffs i-(quarticLocalVectorModel w y).coeffs i)≤_
    simp only [quarticLocalVectorModel,BinaryQuartic.coeffs_ofCoeffs,Function.comp_apply]
    exact he i
  obtain ⟨hdg,ho,hw⟩ := hprec w f g hf hg hd j hj' hc
  have hdy : ((quarticLocalVectorModel w y).integralLift w hg).discInvariant≠0 := by
    intro h
    exact hdg (by rw [←BinaryQuartic.integralLift_discInvariant w _ hg,h,ZeroMemClass.coe_zero])
  refine ⟨?_,?_,hw⟩
  · rw [quarticLocalVectorModel_deltaStar w y hg]
    exact mul_ne_zero (localNatCast_ne_zero w (by decide : (314928:ℕ)≠0)) hdy
  · rw [quarticLocalVectorModel_scaled_order w y hg hdg,hox,ho]

omit v in
theorem quarticVectorPlaceWeight_selectedRecord (a : IntegralContent K) :
    ∃ c : ℕ,0<c ∧ ∀ (S T : Finset (FinitePrime K)) (x y : HomogeneousDiscriminant.AdelicVectors K 5)
      (w : FinitePrime K),
      w∈S∪idealPrimeSupport (quarticDeltaStarData.selectedIdeal S x T)→
      quarticDeltaStarData.eval (x w)≠0→
      localVectorCongruent w (x w) (y w)
        (recordPrecisionOrder S (quarticDeltaStarData.selectedIdeal S x T) c w)→
      quarticVectorPlaceWeight w a (x w)=quarticVectorPlaceWeight w a (y w) := by
  obtain ⟨c,hc,h⟩ := quarticVectorPlaceWeight_scaled_precision a
  refine ⟨c,hc,?_⟩
  intro S T x y w hw hx he
  have hj := quarticDeltaStarData.selectedRecord_precision S T x c w hw
  exact (h w (x w) (y w) hx _ hj.ge he).2.2

end SelmerRank
