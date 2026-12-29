import SelmerRank.CubicShellIntegral
import SelmerRank.QuarticShellAggregation

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicSiegel CubicArchVolume
variable {K : Type} [Field K] [NumberField K] {P D : Type}

def cubicShellOrbitSum (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ :=
  ∑ p ∈ T, U p * (cubicArithmeticOrbitCount p).toReal

theorem cubicBodyAverage_signed
    (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p)) :
    (∀ q, IntegrableOn (cubicShellSigned a Z d T U q) (F q).F (cubicArchHaarMeasure K)) ∧
    cubicShellOrbitSum T U =
      ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ *
        ∑' q : CubicAdelicClass K, ∫ g in (F q).F, cubicShellSigned a Z d T U q g ∂cubicArchHaarMeasure K := by
  obtain ⟨hi,he⟩ := cubicShellSigned_integral a Z d hInv hs hZ hd hdet F T U hf ht
  refine ⟨hi,Eq.trans ?_ he⟩
  have htop (p : T) : cubicArithmeticOrbitCount p.val ≠ ⊤ := by
    let : Finite (CubicSolubleOrbits p.val) := hf p.val p.property
    rw [cubicArithmeticOrbitCount_eq]
    exact ENNReal.div_ne_top (by finiteness) (by exact_mod_cast cubicTorsion_card_ne_zero p.val)
  rw [cubicBodyAverage_eq a Z d hInv hZ hd hdet F hs T U hf ht,
    cubicBodyAverage_eq a Z d hInv hZ hd hdet F hs T (-U) hf ht,
    tsum_fintype,tsum_fintype,ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop p)),
    ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop p)),←Finset.sum_sub_distrib]
  rw [cubicShellOrbitSum,←Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,←sub_mul,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal',Pi.neg_apply]
  rcases le_total 0 (U p.val) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

def cubicShellTotal (hC : LocalConductorInput K) (a : IntegralContent K) (Z : ℝ) :=
  cubicConductorSample a hC ((496:ℝ)^Module.finrank ℚ K * (2*Z)) Z

theorem cubicShellTotal_mem (hC : LocalConductorInput K) (a : IntegralContent K) (Z : ℝ)
    (p : Pair K) :
    p ∈ cubicShellTotal hC a Z ↔
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) := by
  rw [cubicShellTotal,cubicConductorSample_mem]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  have he : archPairHeight (archPairOf p) / (excessNorm a)^12 = correctedHeight (pairClass p) := by
    rw [archPairHeight_pair]
    simpa [pairHeightAt,excessNorm,pairClass] using pairHeightAt_eq a 1 p (by simpa using h.1)
  have hh := h.2.2.2
  refine (conductor_le_height hC (pairClass p)).trans_lt ?_
  rw [←he]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ (pow_pos (zero_lt_one.trans_le
      (excessNorm_one_le a)) 12)).mpr (by rw [mul_comm]; exact hh)) (by positivity)

theorem cubicShellTotal_card (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ≥ (2:ℝ), ((cubicShellTotal hC a Z).card:ℝ) ≤ C * Z^(5/6:ℝ) := by
  obtain ⟨C,hC',hc⟩ := exactRawSample_uniform_volume hBW hA hC hS hP a
  obtain ⟨_,he⟩ := pairVolumeExponent_bounds (K:=K)
  obtain ⟨L,hL,hl⟩ := QuarticComparison.rawPairVolume_abs_le hC hS
  refine ⟨(C+L)*2^(5/6:ℝ),by positivity,?_⟩
  intro Z hZ
  have hz : 1 ≤ Z := by linarith
  let X := (496:ℝ)^Module.finrank ℚ K * (2*Z)
  have hz' := zero_lt_one.trans_le hz
  have h₂ : 1 ≤ 2*Z := by linarith
  have hcard : ((cubicShellTotal hC a Z).card:ℝ) ≤ (exactRawSample hC a X (2*Z)).card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  refine hcard.trans ?_
  have hc' := (abs_le.mp (hc X (2*Z) h₂)).2
  have hl' := (abs_le.mp (hl X (2*Z) (by positivity))).2
  calc
    _ ≤ C*(2*Z)^(pairVolumeExponent K) + L*(2*Z)^(5/6:ℝ) := by linarith
    _ ≤ C*(2*Z)^(5/6:ℝ) + L*(2*Z)^(5/6:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₂ he.le) hC') le_rfl
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz'.le]; ring

def cubicDomainScale (d : ℝ)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) : ℝ :=
  ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ *
    ∑' q : CubicAdelicClass K, (cubicArchHaarMeasure K).real (F q).F

theorem cubicDomainScale_pos (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    0 < cubicDomainScale d F := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  obtain ⟨h₀,htop⟩ := cubicSmallWindow_haar d hd hdet
  rw [cubicDomainScale,tsum_fintype]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos h₀ htop)) ?_
  let q := DoubleCoset.mk (cubicAdelicU (K:=K)) (cubicAdelicDiagonal (K:=K)).range 1
  exact Finset.sum_pos' (fun _ _ => ENNReal.toReal_nonneg)
    ⟨q,Finset.mem_univ _,ENNReal.toReal_pos (F q).volume_pos.ne' (F q).finite⟩

theorem cubicShellCombine
    (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T T₀ : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p))
    (hf₀ : ∀ p ∈ T₀, Finite (CubicSolubleOrbits p))
    (ht₀ : ∀ p ∈ T₀, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p))
    (hT₀ : ∀ p, contentIdeal p = (a.val : NFFractionalIdeal K) →
      quarticShellSlice a Z (archPairOf p) → p ∈ T₀)
    (V : ℝ) (E : CubicAdelicClass K → ℝ)
    (h : ∀ q, IntegrableOn (cubicShellSigned a Z d T U q) (F q).F (cubicArchHaarMeasure K) →
      (∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K) ≠ ⊤ →
      |(∫ g in (F q).F, cubicShellSigned a Z d T U q g ∂cubicArchHaarMeasure K) -
        (cubicArchHaarMeasure K).real (F q).F * V| ≤
        2 * (∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K).toReal + E q) :
    |cubicShellOrbitSum T U - cubicDomainScale d F * V| ≤
      2 * (T₀.card:ℝ) + ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ * ∑' q, E q := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  let μ := cubicArchHaarMeasure K
  let W := cubicSmallWindow K d
  let m := fun q => ∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂μ
  have hmass : (∑' q, m q) ≤ (T₀.card:ℝ≥0∞)*μ W :=
    cubicSectionMass_integral_bound a Z d hInv hs hZ hdet F T₀ ht₀ hT₀ hf₀
  obtain ⟨h₀,htop⟩ := cubicSmallWindow_haar d hd hdet
  have hne := ENNReal.mul_ne_top (by finiteness : (T₀.card:ℝ≥0∞) ≠ ⊤) htop
  have hfin (q) := ENNReal.ne_top_of_tsum_ne_top (hmass.trans_lt (lt_top_iff_ne_top.mpr hne)).ne q
  have hbound := ENNReal.toReal_mono hne hmass
  rw [ENNReal.tsum_toReal_eq hfin,ENNReal.toReal_mul,ENNReal.toReal_natCast] at hbound
  obtain ⟨hi,he⟩ := cubicBodyAverage_signed a Z d hInv hs hZ hd hdet F T U hf ht
  rw [he,cubicDomainScale,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr (measureReal_nonneg (μ:=μ) (s:=W)))]
  have hpos : 0 < μ.real W := ENNReal.toReal_pos h₀ htop
  have hsum : |(∑' q, ∫ g in (F q).F, cubicShellSigned a Z d T U q g ∂μ) -
      (∑' q, μ.real (F q).F)*V| ≤ 2 * (∑' q, (m q).toReal) + ∑' q, E q := by
    simp only [tsum_fintype,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => h q (hi q) (hfin q))
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2)) le_rfl))
    (inv_nonneg.mpr hpos.le)).trans_eq ?_
  change (μ.real W)⁻¹ * (2*((T₀.card:ℝ)*μ.real W) + ∑' q, E q) = _
  rw [mul_add,mul_left_comm (μ.real W)⁻¹ 2,mul_left_comm (μ.real W)⁻¹ (T₀.card:ℝ),
    inv_mul_cancel₀ hpos.ne',mul_one]

end SelmerRank.CubicPoint
