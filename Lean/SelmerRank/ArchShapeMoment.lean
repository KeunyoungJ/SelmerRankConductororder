import SelmerRank.ArchMeasureProduct

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def archForm (p : ArchPair K) : mixedSpace K := 4*p.1^3+27*p.2^2

theorem archForm_real (p : ArchPair K) (v : RealPlaces K) :
    normAtPlace v.val (archForm p) = ‖archLocalForm ((archPlacePairs p).1 v).1 ((archPlacePairs p).1 v).2‖ := by
  rw [normAtPlace_apply_of_isReal v.property]
  rfl

theorem archForm_complex (p : ArchPair K) (v : ComplexPlaces K) :
    normAtPlace v.val (archForm p) = ‖archLocalForm ((archPlacePairs p).2 v).1 ((archPlacePairs p).2 v).2‖ := by
  rw [normAtPlace_apply_of_isComplex v.property]
  rfl

theorem archDisc_norm (p : ArchPair K) (v : InfinitePlace K) :
    normAtPlace v (archDiscriminant p) = 16*normAtPlace v (archForm p) := by
  change normAtPlace v (-16*archForm p) = _
  rw [map_mul]
  have h : normAtPlace v (-16 : mixedSpace K) = 16 := by
    rcases isReal_or_isComplex v with hv|hv
    · rw [normAtPlace_apply_of_isReal hv]
      norm_num
    · rw [normAtPlace_apply_of_isComplex hv]
      norm_num
  rw [h]

def archAnnulus : Set (ArchPair K) :=
  archShell 2 univ \ archShell 1 univ

theorem archAnnulus_measurable : MeasurableSet (archAnnulus : Set (ArchPair K)) :=
  (archShell_measurable 2 MeasurableSet.univ).diff (archShell_measurable 1 MeasurableSet.univ)

theorem archAnnulus_mem (p : ArchPair K) (hp : p ∈ archAnnulus) :
    archDomain p ∧ 1 ≤ archPairHeight p ∧ archPairHeight p < 2 := by
  have h := hp.1
  exact ⟨h.1,le_of_not_gt (fun hh => hp.2 ⟨h.1,hh,mem_univ _⟩),h.2.1⟩

theorem archAnnulus_localBounds : ∃ c H R : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ R ∧
    ∀ p ∈ (archAnnulus : Set (ArchPair K)), ∀ v : InfinitePlace K,
      c ≤ placeHeight p v ∧ placeHeight p v ≤ H ∧
      normAtPlace v p.1 ≤ R ∧ normAtPlace v p.2 ≤ R := by
  obtain ⟨C,hC,h⟩ := archRegion_balance (K := K)
  let H := C*(2:ℝ)^(1/(Module.finrank ℚ K:ℝ))
  have hH : 0 < H := mul_pos (zero_lt_one.trans_le hC) (by positivity)
  refine ⟨C⁻¹,H,max H 1,inv_pos.mpr (zero_lt_one.trans_le hC),hH,by positivity,?_⟩
  intro p hp v
  obtain ⟨hd,hl,hu⟩ := archAnnulus_mem p hp
  obtain ⟨hh₁,hh₂⟩ := h p hd v
  have hlo := Real.one_le_rpow hl (by positivity : 0 ≤ 1/(Module.finrank ℚ K:ℝ))
  have hhi := Real.rpow_le_rpow (archPairHeight_nonneg p) hu.le (by positivity : 0 ≤ 1/(Module.finrank ℚ K:ℝ))
  have hh : placeHeight p v ≤ H := hh₂.trans (mul_le_mul_of_nonneg_left hhi (by linarith))
  refine ⟨(by rw [← one_div]; exact (div_le_div_of_nonneg_right hlo (by linarith)).trans hh₁),hh,?_,?_⟩
  · have h3 : normAtPlace v p.1^3 ≤ H := (le_max_left _ _).trans hh
    by_cases hv : normAtPlace v p.1 ≤ 1
    · exact hv.trans (le_max_right _ _)
    · exact ((show normAtPlace v p.1 ≤ normAtPlace v p.1^3 from by
        simpa using pow_le_pow_right₀ (le_of_not_ge hv) (show 1 ≤ 3 by decide)).trans h3).trans (le_max_left _ _)
  · have h2 : normAtPlace v p.2^2 ≤ H := (le_max_right _ _).trans hh
    by_cases hv : normAtPlace v p.2 ≤ 1
    · exact hv.trans (le_max_right _ _)
    · exact ((show normAtPlace v p.2 ≤ normAtPlace v p.2^2 from by
        simpa using pow_le_pow_right₀ (le_of_not_ge hv) (show 1 ≤ 2 by decide)).trans h2).trans (le_max_left _ _)

theorem archAnnulus_ratio_bound (σ : ℝ) (hσ : 0 < σ) :
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ R ∧ 0 ≤ M ∧
      ∀ p ∈ (archAnnulus : Set (ArchPair K)), (archRatio p)^(-σ) ≤ M*archAnnulusWeight c R σ p := by
  obtain ⟨c,H,R,hc,hH,hR,h⟩ := archAnnulus_localBounds (K := K)
  let M := ∏ v : InfinitePlace K, H^(σ*(v.mult:ℝ))
  have hM : 0 ≤ M := Finset.prod_nonneg fun v _ => Real.rpow_nonneg hH.le _
  refine ⟨c,R,M,hc,hR,hM,?_⟩
  intro p hp
  have hd := (archAnnulus_mem p hp).1
  have hreg := hd.1
  have hF (v : InfinitePlace K) : 0 < normAtPlace v (archForm p) := by
    have hh := (hreg v).2.2
    rw [archDisc_norm] at hh
    linarith
  have hprod : archAnnulusWeight c R σ p =
      ∏ v : InfinitePlace K, (normAtPlace v (archForm p))^(-σ*(v.mult:ℝ)) := by
    unfold archAnnulusWeight
    rw [← show (∏ v : RealPlaces K, (normAtPlace v.val (archForm p))^(-σ*(v.val.mult:ℝ))) =
        ∏ v : RealPlaces K, localAnnulusWeight c R σ ((archPlacePairs p).1 v) from by
      apply Finset.prod_congr rfl
      intro v _
      obtain ⟨hl,hh,hA,hB⟩ := h p hp v.val
      have hmem : (archPlacePairs p).1 v ∈ localAnnulus c R := by
        change ‖p.1.1 v‖ ≤ R ∧ ‖p.2.1 v‖ ≤ R ∧ c ≤ max (‖p.1.1 v‖^3) (‖p.2.1 v‖^2)
        rw [← normAtPlace_apply_of_isReal v.property,← normAtPlace_apply_of_isReal v.property]
        exact ⟨hA,hB,hl⟩
      rw [localAnnulusWeight,indicator_of_mem hmem,archForm_real,mult_isReal]
      norm_num [Module.finrank_self],
      ← show (∏ v : ComplexPlaces K, (normAtPlace v.val (archForm p))^(-σ*(v.val.mult:ℝ))) =
        ∏ v : ComplexPlaces K, localAnnulusWeight c R σ ((archPlacePairs p).2 v) from by
      apply Finset.prod_congr rfl
      intro v _
      obtain ⟨hl,hh,hA,hB⟩ := h p hp v.val
      have hmem : (archPlacePairs p).2 v ∈ localAnnulus c R := by
        change ‖p.1.2 v‖ ≤ R ∧ ‖p.2.2 v‖ ≤ R ∧ c ≤ max (‖p.1.2 v‖^3) (‖p.2.2 v‖^2)
        rw [← normAtPlace_apply_of_isComplex v.property,← normAtPlace_apply_of_isComplex v.property]
        exact ⟨hA,hB,hl⟩
      rw [localAnnulusWeight,indicator_of_mem hmem,archForm_complex,mult_isComplex,Complex.finrank_real_complex]
      push_cast
      ring_nf]
    have he := Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K => v.IsReal)
      (fun v => (normAtPlace v (archForm p))^(-σ*(v.mult:ℝ)))
    let e : {v : InfinitePlace K // ¬v.IsReal} ≃ ComplexPlaces K :=
      Equiv.subtypeEquivRight (fun v => not_isReal_iff_isComplex)
    rw [← Fintype.prod_equiv e (fun v => (normAtPlace v.val (archForm p))^(-σ*(v.val.mult:ℝ)))
      (fun v => (normAtPlace v.val (archForm p))^(-σ*(v.val.mult:ℝ))) (fun v => rfl)]
    exact he
  rw [hprod]
  unfold M
  rw [← Finset.prod_mul_distrib]
  unfold archRatio
  have he (S : Finset (InfinitePlace K)) :
      (∏ v ∈ S, (normAtPlace v (archDiscriminant p)/placeHeight p v)^v.mult)^(-σ) =
        ∏ v ∈ S, (normAtPlace v (archDiscriminant p)/placeHeight p v)^(-σ*(v.mult:ℝ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,
        Real.mul_rpow (pow_nonneg (div_nonneg (hreg v).2.2.le (placeHeight_pos p hreg v).le) _)
          (Finset.prod_nonneg fun w _ => pow_nonneg (div_nonneg (hreg w).2.2.le (placeHeight_pos p hreg w).le) _),
        ih,← Real.rpow_natCast_mul (div_nonneg (hreg v).2.2.le (placeHeight_pos p hreg v).le),
        mul_comm (v.mult:ℝ)]
  rw [he Finset.univ]
  apply Finset.prod_le_prod₀ (fun v _ => Real.rpow_nonneg
    (div_nonneg (hreg v).2.2.le (placeHeight_pos p hreg v).le) _)
  intro v _
  have hh := (h p hp v).2.1
  have hle : normAtPlace v (archForm p)/H ≤
      normAtPlace v (archDiscriminant p)/placeHeight p v := by
    rw [archDisc_norm]
    have h' := div_le_div_of_nonneg_left (hF v).le (placeHeight_pos p hreg v) hh
    exact h'.trans (div_le_div_of_nonneg_right (by linarith [hF v]) (placeHeight_pos p hreg v).le)
  have hn : -σ*(v.mult:ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (Nat.cast_nonneg _)
  calc
    _ ≤ (normAtPlace v (archForm p)/H)^(-σ*(v.mult:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (hF v) hH) hle hn
    _ = _ := by
      rw [Real.div_rpow (hF v).le hH.le,show -σ*(v.mult:ℝ) = -(σ*(v.mult:ℝ)) by ring,
        Real.rpow_neg hH.le,div_inv_eq_mul,mul_comm]

theorem archAnnulus_negativeMoment (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∫⁻ p in (archAnnulus : Set (ArchPair K)), ENNReal.ofReal ((archRatio p)^(-σ)) ∂volume < ∞ := by
  obtain ⟨c,R,M,hc,hR,hM,h⟩ := archAnnulus_ratio_bound (K := K) σ hσ
  let w := archAnnulusWeight (K := K) c R σ
  have hw := archAnnulusWeight_integrable (K := K) c R σ hc hR hσ hσ'
  have hw' : ∫⁻ p, ENNReal.ofReal (w p) ∂volume < ∞ := by
    have hf := hw.hasFiniteIntegral
    unfold HasFiniteIntegral at hf
    simpa only [w,Real.enorm_eq_ofReal_abs,abs_of_nonneg (archAnnulusWeight_nonneg _ _ _ _)] using hf
  have hle : ∀ p ∈ (archAnnulus : Set (ArchPair K)), ENNReal.ofReal ((archRatio p)^(-σ)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (w p) := by
    intro p hp
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (h p hp)
  have hm : (∫⁻ p in (archAnnulus : Set (ArchPair K)), ENNReal.ofReal ((archRatio p)^(-σ)) ∂volume) ≤
      ∫⁻ p in (archAnnulus : Set (ArchPair K)), ENNReal.ofReal M * ENNReal.ofReal (w p) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem archAnnulus_measurable] with p hp
    exact hle p hp
  refine hm.trans_lt ?_
  rw [lintegral_const_mul'' _ ((hw.aestronglyMeasurable.mono_measure Measure.restrict_le_self).aemeasurable.ennreal_ofReal)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hw')

end SelmerRank
