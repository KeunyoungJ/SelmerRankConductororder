import SelmerRank.QuarticInvariantCongruence
import SelmerRank.QuarticLowDiscSolubility

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticTameNormalization_units (hv : (6:𝓞 K)∉v.asIdeal) :
    localValuation v (48:LocalField v)=1 ∧ localValuation v (1728:LocalField v)=1 ∧
      localValuation v (314928:LocalField v)=1 := by
  obtain ⟨h2,h4,h27⟩ := localTame_constants v hv
  have h3 : localValuation v (3:LocalField v)=1 := by
    obtain ⟨_,h⟩ := coeffOrder_two_three v hv
    rw [←map_ofNat (algebraMap K (LocalField v)) 3,localValuation_algebraMap_exp v (by norm_num),h,neg_zero,WithZero.exp_zero]
  refine ⟨?_,?_,?_⟩
  · rw [show (48:LocalField v)=2^4*3 by norm_num,map_mul,map_pow,h2,h3,one_pow,one_mul]
  · rw [show (1728:LocalField v)=4^3*27 by norm_num,map_mul,map_pow,h4,h27,one_pow,one_mul]
  · rw [show (314928:LocalField v)=2^4*27^3 by norm_num,map_mul,map_pow,map_pow,h2,h27,one_pow,one_mul,one_pow]

theorem quarticTame_normalized_values (hv : (6:𝓞 K)∉v.asIdeal) (f : BinaryQuartic (LocalField v)) :
    localValuation v f.normalizedA=localValuation v f.I ∧
      localValuation v f.normalizedB=localValuation v f.J := by
  obtain ⟨hA,hB,_⟩ := quarticTameNormalization_units v hv
  constructor
  · rw [BinaryQuartic.normalizedA,map_div₀,Valuation.map_neg,hA,div_one]
  · rw [BinaryQuartic.normalizedB,map_div₀,Valuation.map_neg,hB,div_one]

theorem quarticTame_integral_invariants (hv : (6:𝓞 K)∉v.asIdeal) (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) :
    localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 := by
  rw [(quarticTame_normalized_values v hv f).1,(quarticTame_normalized_values v hv f).2]
  have hI : (LocalIntegers v).subtype (f.integralLift v hf).I=f.I := by
    rw [←BinaryQuartic.map_I_ring,BinaryQuartic.integralLift_map]
  have hJ : (LocalIntegers v).subtype (f.integralLift v hf).J=f.J := by
    rw [←BinaryQuartic.map_J_ring,BinaryQuartic.integralLift_map]
  rw [←hI,←hJ]
  exact ⟨(f.integralLift v hf).I.property,(f.integralLift v hf).J.property⟩

theorem quarticTame_low_disc_content (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant≤1) :
    quarticPlaceContent v f=0 := by
  obtain ⟨hA,hB⟩ := quarticTame_integral_invariants v hv f hf
  have hz : ¬(localValuation v f.normalizedA≤residueThreshold 4 ∧
      localValuation v f.normalizedB≤residueThreshold 6) := by
    rintro ⟨ha,hb⟩
    rw [(quarticTame_normalized_values v hv f).1] at ha
    rw [(quarticTame_normalized_values v hv f).2] at hb
    have h4 := (localTame_constants v hv).2.1
    have hI : localValuation v (4*f.I^3)≤residueThreshold 12 := by
      rw [map_mul,map_pow,h4,one_mul,show (12:ℕ)=4*3 by decide,←residueThreshold_pow]
      exact pow_le_pow_left' ha 3
    have hJ : localValuation v (f.J^2)≤residueThreshold 12 := by
      rw [map_pow,show (12:ℕ)=6*2 by decide,←residueThreshold_pow]
      exact pow_le_pow_left' hb 2
    have hdisc : localValuation v f.discInvariant≤residueThreshold 12 :=
      ((localValuation v).map_sub _ _).trans (max_le hI hJ)
    have hdn : (f.integralLift v hf).discInvariant≠0 := by
      intro h
      exact hd (by rw [←BinaryQuartic.integralLift_discInvariant v f hf,h,ZeroMemClass.coe_zero])
    rw [←BinaryQuartic.integralLift_discInvariant v f hf,localNatOrder_val v _ hdn,residueThreshold,
      residueThreshold,WithZero.exp_le_exp] at hdisc
    omega
  have he := (quarticPlaceContent_thresholds v 0 (by decide) f hd).mpr
    ⟨by simpa using hA,by simpa using hB,by
      intro h
      exact hz ⟨by simpa [residueThreshold] using h.1,by simpa [residueThreshold] using h.2⟩⟩
  exact he.2.2

theorem quarticPlaceWeight_good_low_disc (a : IntegralContent K)
    (hv : v∉smallPrimes K 6) (ha : contentAt a v=0)
    (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0)
    (hν : localNatOrder v (f.integralLift v hf).discInvariant≤1) :
    quarticPlaceWeight v (contentAt a v) f=1 := by
  have hv' : (6:𝓞 K)∉v.asIdeal := fun h=>hv (Or.inl h)
  obtain ⟨hA,hB⟩ := quarticTame_integral_invariants v hv' f hf
  rw [ha]
  exact quarticPlaceWeight_low_disc v 0 f hf hd hν hA hB
    (quarticTame_low_disc_content v hv' f hf hd hν) (quarticLocalSoluble_outside_smallPrimes v hv f hf hd hν)

end SelmerRank
