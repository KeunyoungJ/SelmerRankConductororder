import SelmerRank.CubicCuspComparison
import SelmerRank.CubicConductorLabels

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicSiegel CubicArchVolume HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}

theorem cubicShellIntegralError {G : Type} [MeasurableSpace G] (μ : Measure G) (F V : Set G)
    (hV : MeasurableSet V) (hv : V ⊆ F) (hF : μ F ≠ ⊤)
    (f : G → ℝ) (s : G → ℝ≥0∞) (hfin : (∫⁻ g in F, s g ∂μ) ≠ ⊤)
    (v B C L : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hf : IntegrableOn f F μ)
    (hbody : (∫⁻ g in V, ENNReal.ofReal |f g-v| ∂μ) ≤
      2*(∫⁻ g in V, s g ∂μ) + ENNReal.ofReal B)
    (hcusp : (∫⁻ g in F \ V, ENNReal.ofReal |f g| ∂μ) ≤
      (∫⁻ g in F \ V, s g ∂μ) + ENNReal.ofReal C)
    (hvol : μ (F \ V) ≤ ENNReal.ofReal L) :
    |(∫ g in F, f g ∂μ) - μ.real F * v| ≤
      2 * (∫⁻ g in F, s g ∂μ).toReal + B + C + |v| * L := by
  have hconst : (∫ _g in F, v ∂μ) = μ.real F * v := by rw [setIntegral_const,smul_eq_mul]
  rw [←hconst,←integral_sub hf (integrableOn_const hF)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [←Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [Real.enorm_eq_ofReal_abs]
  rw [←lintegral_inter_add_sdiff _ F hV,Set.inter_eq_self_of_subset_right hv]
  have htail : (∫⁻ g in F \ V, ENNReal.ofReal |f g-v| ∂μ) ≤
      (∫⁻ g in F \ V, s g ∂μ) + ENNReal.ofReal C + ENNReal.ofReal |v| * ENNReal.ofReal L := by
    refine le_trans ?_ (add_le_add hcusp (mul_le_mul' le_rfl hvol))
    rw [←setLIntegral_const,←lintegral_add_right _ measurable_const]
    exact lintegral_mono fun g => (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le
  refine (add_le_add hbody htail).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) hC,
    ENNReal.ofReal_add (by positivity) hB,ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal hfin,
    ←lintegral_inter_add_sdiff _ F hV,Set.inter_eq_self_of_subset_right hv,mul_add]
  have h : (∫⁻ g in F \ V, s g ∂μ) ≤ 2*(∫⁻ g in F \ V, s g ∂μ) :=
    le_mul_of_one_le_left' (by norm_num)
  simp only [add_assoc,add_left_comm,add_comm]
  gcongr

variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (k : ℕ)
    (Ω : (P × ArchPair K) × D → Prop) (u : CubicBodyLabels K k → ℝ)
    (t : CubicBodyLabels K k → P) (q : CubicAdelicClass K)

def cubicShellMain (d Z : ℝ) :=
  (3:ℝ)⁻¹ ^ Module.finrank ℚ K * cubicShellHaarMain a S k Ω u t d Z

theorem cubicShellMain_bound
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hS : quarticWeightExceptionalPlaces a ⊆ S) (hk : 6 ≤ k) (hu : ∀ l, |u l| ≤ 1)
    (d Z : ℝ) (hZ : 0 < Z) :
    |cubicShellMain a S k Ω u t d Z| ≤
      ((3:ℝ)⁻¹ ^ Module.finrank ℚ K * cubicArchScale K d * bodyShellBound a 1) * Z^(5/6:ℝ) := by
  let w := cubicShellLabelWeight a k Ω u t Z
  have hw := cubicShellLabelWeight_abs a k Ω u t hu Z hZ
  have hi : |∫ y, bodyFiniteFull a S k w y ∂vectorLaw K 10| ≤ 1 := by
    let : IsProbabilityMeasure (vectorLaw K 10) := by unfold vectorLaw; infer_instance
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound : ∀ y, ‖bodyFiniteFull a S k w y‖ ≤ 1 := by
      intro y
      rw [bodyFiniteFull,Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubicFullVectorWeight_mem a y).1]
      exact (mul_le_of_le_one_right (cubicFullVectorWeight_mem a y).1 (hw _)).trans
        (cubicFullVectorWeight_mem a y).2
    exact (integral_mono (bodyFiniteFull_integrable a S k w hInv hs hS hk hw).norm
      (integrable_const (1:ℝ)) hbound).trans_eq (by simp)
  have hscale := cubicArchScale_nonneg (K:=K) d
  have hb := bodyShellBound_pos a Z hZ
  rw [cubicShellMain,cubicShellHaarMain,←mul_assoc,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (3:ℝ)⁻¹ ^ Module.finrank ℚ K * (cubicArchScale K d * bodyShellBound a Z))]
  refine (mul_le_of_le_one_right (by positivity) hi).trans_eq ?_
  have hn := zero_lt_one.trans_le (excessNorm_one_le a)
  rw [bodyShellBound,bodyShellBound,←mul_assoc ((excessNorm a)^12) 2 Z,Real.mul_rpow (by positivity) hZ.le]
  ring

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem cubicShellIntegral_saving
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (hk : 6 ≤ k) (hΩ : RealExpRegion _ Ω)
    (β : BetaDomain (cubicAdelicNormalizedBeta q))
    {B d : ℝ} (hw : GoodWindow K B d) (hd : 0 < d) (ha : ShellBound a B)
    (δ ρ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/4) (hsmall : δ*(2*k*10+3:ℕ) < cubicLatticeSaving K/2)
    (hρ : 0 < ρ) (hρ' : 20*ρ < δ/512/96) (hbox : 10*ρ ≤ cubicLatticeSaving K) :
    ∃ M Z₀ : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      ∀ (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P)
        (T : Finset (Pair K)) (U : Pair K → ℝ),
      (∀ l, |u l| ≤ 1) → (∀ p, |U p| ≤ 1) → cubicShellTestMatches a S k Ω u t q Z T U →
      IntegrableOn (cubicShellSigned a Z d T U q) β.F (cubicArchHaarMeasure K) →
      (∫⁻ g in β.F, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K) ≠ ⊤ →
      |(∫ g in β.F, cubicShellSigned a Z d T U q g ∂cubicArchHaarMeasure K) -
        (cubicArchHaarMeasure K).real β.F * cubicShellMain a S k Ω u t d Z| ≤
        2 * (∫⁻ g in β.F, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K).toReal +
        M * Z^(5/6-min (δ/512/192) (ρ/(6*(Module.finrank ℚ K:ℝ)))) := by
  obtain ⟨H,M,Z₀,hH,hbound,hM,hZ₀,hfull⟩ :=
    cubicShellFullSum_average a S k Ω q hBW hA hC hst hP negative h hInv hs C hf hS hk hΩ
      β hw hd ha δ ρ hδ hδ' hsmall hρ hρ' hbox
  obtain ⟨N,hN,hcusp⟩ := cubicShellSigned_cusp a d q hInv β hw.det
  obtain ⟨L,hL,hvol⟩ := β.tail_volume
  let J := (3:ℝ)⁻¹ ^ Module.finrank ℚ K
  let W := J * cubicArchScale K d * bodyShellBound a 1
  have hJ : 0 ≤ J := by unfold J; positivity
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hJ (cubicArchScale_nonneg d)) (bodyShellBound_pos a 1 zero_lt_one).le
  refine ⟨J*M+N+W*L,Z₀,by positivity,hZ₀,?_⟩
  intro Z hZ u t T U hu hU hm hi hfin
  have hz : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le hz
  let G := β.body (cubicBodyCutoff K Z ρ)
  let μ := cubicArchHaarMeasure K
  let A := fun g => if hg : g ∈ G then
    (cubicBetaBody_support_finite q β (cubicSmallWindow K d) (cubicSmallWindow_compact d hw.det)
      H hH Z ρ hz g hg).toFinset else ∅
  let V := cubicShellHaarMain a S k Ω u t d Z
  let e := 5/6-δ/512/192
  let f := cubicShellSigned a Z d T U q
  let s := cubicSectionMass a q d Z
  have hbody : (∫⁻ g in G, ENNReal.ofReal |f g - J*V| ∂μ) ≤
      2*(∫⁻ g in G, s g ∂μ) + ENNReal.ofReal (J*M*Z^e) := by
    have hpoint (g) (hg : g ∈ G) :
        ENNReal.ofReal |f g - J*V| ≤ 2*s g +
          ENNReal.ofReal J * ENNReal.ofReal |cubicShellFullSum a S k Ω u t q d Z g (A g) - V| := by
      let R := cubicShellFullSum a S k Ω u t q d Z g (A g)
      refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ (J*R) _)).trans (ENNReal.ofReal_add_le.trans ?_)
      rw [←mul_sub,abs_mul,abs_of_nonneg hJ,ENNReal.ofReal_mul hJ]
      refine add_le_add ?_ le_rfl
      apply cubicShellFullSum_comparison a S k Ω u t q d Z g T U hInv hz'
        (shellSection_injective hw a ha Z hz') hu hU hm
      · intro x hx
        unfold A at hx
        rw [dite_eq_left hg] at hx
        exact ((Set.Finite.mem_toFinset _).mp hx).2
      · intro x hx
        unfold A
        rw [dite_eq_left hg]
        apply (Set.Finite.mem_toFinset _).mpr
        obtain ⟨hn,hp,b,hb,he⟩ := cubicBodyArchWeight_support a Z d g x.val hx
        exact ⟨⟨b,hb,_,hbound Z hz' _ hp,he⟩,hn⟩
    refine (setLIntegral_mono' (β.body_measurable _) hpoint).trans ?_
    have hs' : Measurable (fun g => 2*s g) :=
      (cubicSectionMass_measurable a Z d hInv hz' hw.det q).const_mul 2
    rw [lintegral_add_left hs',
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by finiteness),
      mul_assoc J M,ENNReal.ofReal_mul hJ]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (hfull Z hZ hz u t hu))
  let r := ρ/(6*(Module.finrank ℚ K:ℝ))
  let D' := cubicBodyCutoff K Z ρ
  have hD := cubicBodyCutoff_pos (K:=K) Z ρ hz'
  have hi' := cubicShellIntegralError μ β.F G (β.body_measurable _) Set.inter_subset_left β.finite
    f s hfin (J*V) _ _ _ (by positivity) (by positivity) (by positivity) hi hbody
    (hcusp Z hz' T U hU D' hD) (hvol D' hD)
  refine hi'.trans ?_
  let b := 5/6-min (δ/512/192) r
  have he : e ≤ b := sub_le_sub_left (min_le_left _ _) _
  have hr : 5/6-r ≤ b := sub_le_sub_left (min_le_right _ _) _
  rw [add_mul,add_mul,←add_assoc,←add_assoc]
  have hV : |J*V| ≤ W*Z^(5/6:ℝ) :=
    cubicShellMain_bound a S k Ω u t hInv hs hS hk hu d Z hz'
  have hZr : D'⁻¹ = Z^(-r) := (Real.rpow_neg hz'.le _).symm
  rw [hZr]
  refine add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz he) (mul_nonneg hJ hM))) ?_) ?_
  · rw [mul_assoc,←Real.rpow_add hz',←sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz hr) hN
  · refine (mul_le_mul_of_nonneg_right hV (by positivity)).trans ?_
    rw [show W*Z^(5/6:ℝ)*(L*Z^(-r)) = W*L*(Z^(5/6:ℝ)*Z^(-r)) by ring,
      ←Real.rpow_add hz',←sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz hr) (mul_nonneg hW hL)

end SelmerRank.CubicPoint
