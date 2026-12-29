import SelmerRank.QuarticBodyTail
import SelmerRank.QuarticCylinderMainTerm
import SelmerRank.QuarticCompletedPairVolume

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticArchChart
variable {K : Type} [Field K] [NumberField K]

local instance bodyVectorProbability : IsProbabilityMeasure (vectorLaw K 5) := by
  unfold vectorLaw
  infer_instance

section
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
    (w : QuarticBodyLabels K c→ℝ)

def bodyRecordSet (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    Set (AdelicVectors K 5) := quarticRecordResidue S I c ⁻¹' {z.2}

theorem bodyRecordSet_measurable (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    MeasurableSet (bodyRecordSet S c I z) := by
  have he : bodyRecordSet S c I z=
      ⋂ v : QuarticRecordPlaces S I,(fun y : AdelicVectors K 5=>y v.val) ⁻¹'
        (localVectorResidue v.val 5 (quarticRecordOrders S I c v) ⁻¹' {z.2 v}) := by
    ext y
    simp only [bodyRecordSet,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    exact funext_iff
  rw [he]
  exact MeasurableSet.iInter (fun v=>(localVectorResidue_fiber_measurable _ _ _ _).preimage
    (measurable_pi_apply v.val))

theorem bodyRecordSet_mass (q : QuarticAdelicClass K)
    (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    let β := quarticNormalizedVectorChange q
    (twistedVectorLaw β).real
      (twistedResidue β (QuarticRecordPlaces S I) (quarticRecordOrders S I c) ⁻¹' {z.2})=
    (vectorLaw K 5).real (bodyRecordSet S c I z) := by
  intro β
  rw [Measure.real_def,Measure.real_def,twistedVectorLaw,(twistedVectorEquiv β).map_apply]
  congr 2
  ext x
  change quarticRecordResidue S I c ((twistedVectorEquiv β).symm (twistedVectorEquiv β x))=z.2 ↔ _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

def bodyFiniteTrunc (Y : ℝ) (y : AdelicVectors K 5) : ℝ :=
  quarticDeltaStarData.truncatedWeight S Y
    (signedRecordWeight S (quarticRecordPlaceWeight a) (fun x J=>w (quarticBodyLabels c x J))) y

def bodyFiniteBranch (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    AdelicVectors K 5→ℝ :=
  (bodyRecordSet S c I z).indicator (fun _=>quarticRecordCoefficient a S I c w z)

theorem bodyFiniteBranch_integrable (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    Integrable (bodyFiniteBranch a S c w I z) (vectorLaw K 5) :=
  (integrable_const _).indicator (bodyRecordSet_measurable S c I z)

theorem bodyFiniteBranch_integral (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) :
    (∫ y,bodyFiniteBranch a S c w I z y ∂vectorLaw K 5)=
      quarticRecordCoefficient a S I c w z * (vectorLaw K 5).real (bodyRecordSet S c I z) := by
  rw [bodyFiniteBranch,integral_indicator (bodyRecordSet_measurable S c I z),
    setIntegral_const,smul_eq_mul,mul_comm]

theorem bodyAux_total (p : ArchPair K) :
    quarticBodyAux c (fun _ : (Unit × ArchPair K) × Unit=>True) w (fun _=>()) p =
      fun x J=>w (quarticBodyLabels c x J) := by
  funext x J
  simp [quarticBodyAux]

theorem bodyFiniteTrunc_expansion (hc : quarticBodyPrecision a≤c)
    (Y : ℝ) (y : AdelicVectors K 5) (hy : quarticRecordGood y) :
    bodyFiniteTrunc a S c w Y y=
      ∑ I∈(finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z,bodyFiniteBranch a S c w I z y := by
  have h := quarticRecordPointTerm_expansion a S c (fun _ : (Unit × ArchPair K) × Unit=>True)
    w (fun _=>()) 0 hc y hy Y
  simpa only [bodyFiniteTrunc,bodyAux_total,quarticRecordPointTerm,bodyFiniteBranch,bodyRecordSet,
    Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,exists_const,true_and,and_true,ite_true] using h

theorem bodyFiniteTrunc_integral (hc : quarticBodyPrecision a≤c) (Y : ℝ) :
    Integrable (bodyFiniteTrunc a S c w Y) (vectorLaw K 5) ∧
    (∫ y,bodyFiniteTrunc a S c w Y y ∂vectorLaw K 5)=
      ∑ I∈(finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z,quarticRecordCoefficient a S I c w z * (vectorLaw K 5).real (bodyRecordSet S c I z) := by
  let (I : NonzeroIntegralIdeal K) : Fintype (QuarticRecordCylinders S I c) :=
    @Fintype.ofFinite _ (quarticRecordCylinders_finite S I c)
  let T := (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset
  let f (I : NonzeroIntegralIdeal K) (y : AdelicVectors K 5) :=
    ∑ z,bodyFiniteBranch a S c w I z y
  have he : bodyFiniteTrunc a S c w Y=ᵐ[vectorLaw K 5] fun y=>∑ I∈T,f I y := by
    filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
    rw [bodyFiniteTrunc_expansion a S c w hc Y y hy]
    simp_rw [finsum_eq_sum_of_fintype]
    rfl
  have hi (I : NonzeroIntegralIdeal K) : Integrable (f I) (vectorLaw K 5) :=
    integrable_finsetSum _ (fun z _=>bodyFiniteBranch_integrable a S c w I z)
  refine ⟨(integrable_finsetSum _ (fun I _=>hi I)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun I _=>hi I)]
  refine Finset.sum_congr rfl fun I _=>?_
  unfold f
  rw [integral_finsetSum _ (fun z _=>bodyFiniteBranch_integrable a S c w I z),
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun z _=>bodyFiniteBranch_integral a S c w I z

end

section
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (c : ℕ) (w : QuarticBodyLabels K c→ℝ)

def bodyFullLabel (y : AdelicVectors K 5)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : QuarticBodyLabels K c :=
  let S := primes.val
  quarticBodyLabels c y (S∪quarticDeltaStarData.activePrimes S y)

def bodyFiniteFull (y : AdelicVectors K 5)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ :=
  quarticFullVectorWeight a y * w (bodyFullLabel a c y primes)

theorem bodyFiniteFull_eq (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    bodyFiniteFull a c w y primes=
      signedRecordWeight S (quarticRecordPlaceWeight a) (fun x J=>w (quarticBodyLabels c x J))
        y (quarticDeltaStarData.activePrimes S y) := by
  dsimp only
  rw [quarticDeltaStarData.signedRecordWeight_full,bodyFiniteFull,
    quarticFullVectorWeight_eq_active a y hy.1 hy.2 primes]
  rfl

theorem bodyFiniteTrunc_eventually (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    ∀ᶠ Y : ℝ in atTop,bodyFiniteTrunc a primes.val c w Y y=
      bodyFiniteFull a c w y primes := by
  let S := primes.val
  let A := quarticDeltaStarData.activePrimes S y
  let N := (quarticDeltaStarData.selectedIdeal S y A).val.absNorm
  filter_upwards [eventually_ge_atTop (N:ℝ)] with Y h
  rw [bodyFiniteFull_eq a c w y hy primes,bodyFiniteTrunc,truncatedWeight]
  rw [←recordDifference_exact A (signedRecordWeight S (quarticRecordPlaceWeight a)
    (fun x J=>w (quarticBodyLabels c x J)) y)]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro T hT
  exact (Nat.cast_le.mpr (quarticDeltaStarData.selectedIdeal_norm_mono S y
    (Finset.mem_powerset.mp hT))).trans h

theorem bodyFiniteFull_integrable (hc : quarticBodyPrecision a≤c)
    (hw : ∀ l,|w l|≤1)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    Integrable (fun y => bodyFiniteFull a c w y primes) (vectorLaw K 5) := by
  have hm : AEStronglyMeasurable (fun y => bodyFiniteFull a c w y primes) (vectorLaw K 5) := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
      (fun Y=>(bodyFiniteTrunc_integral a primes.val c w hc Y).1.1)
    filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
    exact tendsto_const_nhds.congr' ((bodyFiniteTrunc_eventually a c w y hy primes).mono (fun _ h=>h.symm))
  refine (integrable_const (1:ℝ)).mono' hm ?_
  filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
  rw [Real.norm_eq_abs,bodyFiniteFull_eq a c w y hy primes]
  exact signedRecordWeight_abs _ _ _ (quarticRecordPlaceWeight_abs a) (fun x J=>hw _) _ _

def bodyRecordPenalty (Y : ℝ)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ :=
  (∑' I,quarticDeltaStarData.weightedRecordMass primes.val I)/Y^(1/24:ℝ)

theorem bodyRecordPenalty_nonneg (Y : ℝ) (hY : 0<Y)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : 0≤bodyRecordPenalty a Y primes :=
  div_nonneg (tsum_nonneg (quarticDeltaStarData.weightedRecordMass_nonneg _))
    (Real.rpow_pos_of_pos hY _).le

theorem bodyFiniteFull_penalty (hc : quarticBodyPrecision a≤c) (hw : ∀ l,|w l|≤1)
    (q : QuarticAdelicClass K) (Y : ℝ) (hY : 0<Y)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    |(∫ y,bodyFiniteFull a c w y primes ∂vectorLaw K 5)-
      ∫ y,bodyFiniteTrunc a primes.val c w Y y ∂vectorLaw K 5| ≤
      bodyRecordPenalty a Y primes := by
  have h := quarticBodyAux_haar_tail a c (fun _ : (Unit × ArchPair K) × Unit=>True) w
    (fun _=>()) hw 0 q Y hY primes
  dsimp only at h
  rw [twistedVectorLaw_integral] at h
  simp only [MeasurableEquiv.symm_apply_apply,quarticBodyFullAux,bodyAux_total] at h
  rw [←integral_sub (bodyFiniteFull_integrable a c w hc hw primes)
    (bodyFiniteTrunc_integral a _ c w hc Y).1,←Real.norm_eq_abs]
  apply (norm_integral_le_lintegral_norm _).trans
  rw [←ENNReal.toReal_ofReal (bodyRecordPenalty_nonneg a Y hY primes)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  simp only [Real.norm_eq_abs]
  exact h

end

section
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable (a : IntegralContent K) (c : ℕ) (Ω : (P × ArchPair K) × D → Prop)
    (u : QuarticBodyLabels K c→ℝ) (t : QuarticBodyLabels K c→P)

def bodyShellBound (Z : ℝ) : ℝ :=
  ((excessNorm a)^12*(2*Z))^(5/6:ℝ) * (shapeMeasure K).real Set.univ

theorem bodyShellBound_pos (Z : ℝ) (hZ : 0<Z) : 0<bodyShellBound a Z := by
  let := shapeMeasure_finite (K:=K)
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (pow_pos
    (zero_lt_one.trans_le (excessNorm_one_le a)) _) (by positivity)) _)
    (ENNReal.toReal_pos shapeMeasure_positive.ne' (measure_ne_top _ _))

theorem shellBase_le_bound (Z : ℝ) (hZ : 0<Z) (x : P) :
    volume.real (shellBase Ω a Z x) ≤ bodyShellBound a Z := by
  let := shapeMeasure_finite (K:=K)
  let B := (excessNorm a)^12*(2*Z)
  have hB : 0<B := mul_pos (pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _) (by positivity)
  have hs : shellBase Ω a Z x ⊆ archShell B Set.univ :=
    fun _ h=>⟨h.1.1,h.1.2.2,Set.mem_univ _⟩
  have hv := measure_mono (μ:=volume) hs
  rw [archShell_volume B hB MeasurableSet.univ] at hv
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hB.le _)] at hh
  exact hh

def bodyShellLabelWeight (Z : ℝ) (l : QuarticBodyLabels K c) : ℝ :=
  u l * volume.real (shellBase Ω a Z (t l)) / bodyShellBound a Z

theorem bodyShellLabelWeight_abs (hu : ∀ l,|u l|≤1) (Z : ℝ) (hZ : 0<Z) :
    ∀ l,|bodyShellLabelWeight a c Ω u t Z l|≤1 := by
  intro l
  rw [bodyShellLabelWeight,abs_div,abs_mul,abs_of_nonneg measureReal_nonneg,
    abs_of_pos (bodyShellBound_pos a Z hZ),div_le_iff₀ (bodyShellBound_pos a Z hZ),one_mul]
  exact (mul_le_of_le_one_left measureReal_nonneg (hu l)).trans (shellBase_le_bound a Ω Z hZ _)

theorem bodyShellLabelWeight_coeff (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (z : QuarticRecordCylinders S I c) (Z : ℝ) (hZ : 0<Z) :
    bodyShellBound a Z * quarticRecordCoefficient a S I c (bodyShellLabelWeight a c Ω u t Z) z=
      quarticRecordCoefficient a S I c u z *
        volume.real (shellBase Ω a Z (quarticRecordParameter S I c t z)) := by
  have hb := (bodyShellBound_pos a Z hZ).ne'
  unfold quarticRecordCoefficient
  split
  · unfold signedRecordWeight bodyShellLabelWeight quarticRecordParameter
    field_simp
  · simp

def bodyArchScale (K : Type) [Field K] [NumberField K] : ℝ :=
  (archStandardMass K).toReal * (1536:ℝ)^Module.finrank ℚ K /
    (ZLattice.covolume (mixedEmbedding.integerLattice K))^5

theorem bodyArchScale_pos : 0<bodyArchScale K := by
  obtain ⟨_,_,_,_,_,h₀,h₁⟩ := archStandardMass_spec (K:=K)
  exact div_pos (mul_pos (ENNReal.toReal_pos h₀ h₁) (by positivity))
    (pow_pos (integerLattice_covolume_pos (K:=K)) _)

def bodyHaarMain (Z : ℝ)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ :=
  bodyArchScale K * ∫ y,quarticFullVectorWeight a y *
    (u (bodyFullLabel a c y primes) * volume.real (shellBase Ω a Z (t (bodyFullLabel a c y primes))))
      ∂vectorLaw K 5

theorem bodyHaarMain_eq (Z : ℝ) (hZ : 0<Z)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    bodyHaarMain a c Ω u t Z primes =
      bodyArchScale K * bodyShellBound a Z *
        ∫ y,bodyFiniteFull a c (bodyShellLabelWeight a c Ω u t Z) y primes ∂vectorLaw K 5 := by
  rw [bodyHaarMain,mul_assoc]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold bodyFiniteFull bodyShellLabelWeight
  have hb := (bodyShellBound_pos a Z hZ).ne'
  field_simp

theorem bodyHaarError_power (Z δ : ℝ) (hZ : 0<Z)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    bodyArchScale K * bodyShellBound a Z * bodyRecordPenalty a (Z^δ) primes=
      (bodyArchScale K * bodyShellBound a 1 * bodyRecordPenalty a 1 primes)*Z^(5/6-δ/24:ℝ) := by
  have hn := zero_lt_one.trans_le (excessNorm_one_le a)
  rw [bodyShellBound,bodyShellBound,bodyRecordPenalty,bodyRecordPenalty,
    ←mul_assoc ((excessNorm a)^12) 2 Z,Real.mul_rpow (by positivity) hZ.le,
    Real.one_rpow,div_one,mul_one,←Real.rpow_mul hZ.le,Real.rpow_sub hZ,
    show δ*(1/24:ℝ)=δ/24 by ring]
  ring

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem quarticBodyCylinderMain_integral (hc : quarticBodyPrecision a≤c)
    (hΩ : RealExpRegion _ Ω) (S : Finset (FinitePrime K)) (Y Z : ℝ) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodyCylinderMain a S c Ω u t Y Z hZ q g =
      bodyArchScale K * bodyShellBound a Z *
        ∫ y,bodyFiniteTrunc a S c (bodyShellLabelWeight a c Ω u t Z) Y y ∂vectorLaw K 5 := by
  rw [quarticBodyCylinderMain,(bodyFiniteTrunc_integral a S c _ hc Y).2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _=>?_
  let : Fintype (QuarticRecordCylinders S I c) :=
    @Fintype.ofFinite _ (quarticRecordCylinders_finite S I c)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _=>?_
  rw [mul_assoc (bodyArchScale K),←mul_assoc (bodyShellBound a Z),
    bodyShellLabelWeight_coeff a c Ω u t S I z Z hZ,bodyArchScale]
  have hm := bodyRecordSet_mass S c q I z
  dsimp only at hm
  rw [←hm]
  let x := quarticRecordParameter S I c t z
  let β := quarticNormalizedVectorChange q
  let m := (twistedVectorLaw β).real (twistedResidue β (QuarticRecordPlaces S I)
    (quarticRecordOrders S I c) ⁻¹' {z.2})
  calc
    _ = quarticRecordCoefficient a S I c u z *
        ((archStandardMass K).toReal * ((1536:ℝ)^(Module.finrank ℚ K) *
          volume.real (shellBase Ω a Z x)) / ZLattice.covolume (quarticCoefficientLattice q)) * m := by
      rw [←shellWindow_sum_real hΩ a Z hZ g x]
      simp only [Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _=>Finset.sum_congr rfl fun b _=>?_
      dsimp only [x,m,β]
      ring
    _ = _ := by
      rw [quarticCoefficientLattice_covolume]
      dsimp only [x,m,β]
      ring

theorem quarticBodyCylinderMain_haar_tail (hc : quarticBodyPrecision a≤c)
    (hΩ : RealExpRegion _ Ω) (hu : ∀ l,|u l|≤1) (Y Z : ℝ) (hY : 0<Y) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    |quarticBodyCylinderMain a primes.val c Ω u t Y Z hZ q g-
      bodyHaarMain a c Ω u t Z primes| ≤ bodyArchScale K * bodyShellBound a Z * bodyRecordPenalty a Y primes := by
  rw [quarticBodyCylinderMain_integral a c Ω u t hc hΩ,bodyHaarMain_eq a c Ω u t Z hZ primes,
    ←mul_sub,abs_mul,abs_of_pos (mul_pos bodyArchScale_pos (bodyShellBound_pos a Z hZ)),
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (bodyFiniteFull_penalty a c _ hc (bodyShellLabelWeight_abs a c Ω u t hu Z hZ) q Y hY primes)
    (mul_pos bodyArchScale_pos (bodyShellBound_pos a Z hZ)).le

end

end SelmerRank.QuarticPoint
