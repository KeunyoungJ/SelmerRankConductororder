import SelmerRank.CubicShellAverage

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (k : ℕ)
    (Ω : (P × ArchPair K) × D → Prop) (u : CubicBodyLabels K k → ℝ)
    (t : CubicBodyLabels K k → P) (q : CubicAdelicClass K)

def cubicShellFullSum (d Z : ℝ) (g : CubicArchGroup K) (A : Finset (CubicBodyPoint q)) : ℝ :=
  ∑ x ∈ A, cubicBodyFull a S k (cubicShellWindowGraph Ω d) u
    (fun l => cubicShellParams a Z g (t l)) q x

theorem cubicShellFullSum_error (d Z Y : ℝ) (g : CubicArchGroup K) (A : Finset (CubicBodyPoint q)) :
    ENNReal.ofReal |cubicShellFullSum a S k Ω u t q d Z g A -
      ∑ x ∈ A, cubicBodyTruncated a S k (cubicShellWindowGraph Ω d) u
        (fun l => cubicShellParams a Z g (t l)) q Y x| ≤
      ∑ x ∈ A, cubicBodyError a k (cubicShellWindowGraph Ω d) u
        (fun l => cubicShellParams a Z g (t l)) q S Y x := by
  rw [cubicShellFullSum,←Finset.sum_sub_distrib]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  rfl

theorem cubicShellSaving_exponents (K : Type) [Field K] [NumberField K] (k : ℕ) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < 1/4 ∧ δ*(2*k*10+3:ℕ) < cubicLatticeSaving K/2 ∧
      0 < ρ ∧ 20*ρ < δ/512/96 ∧ 10*ρ ≤ cubicLatticeSaving K := by
  have hs := cubicLatticeSaving_pos (K:=K)
  let c : ℝ := (2*k*10+3:ℕ)
  have hc : 0 < c := by unfold c; positivity
  let δ := min (1/8) (cubicLatticeSaving K / (4*c))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let ρ := min (δ/2000000) (cubicLatticeSaving K/20)
  refine ⟨δ,ρ,hδ,(min_le_left _ _).trans_lt (by norm_num),?_,lt_min (by positivity) (by positivity),?_,?_⟩
  · have h : δ ≤ cubicLatticeSaving K / (4*c) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 4*c)).mp h
    change δ*c < _
    linarith
  · have h : ρ ≤ δ/2000000 := min_le_left _ _
    linarith
  · have h : ρ ≤ cubicLatticeSaving K/20 := min_le_right _ _
    linarith

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem cubicShellFullSum_average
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
    ∃ H M Z₀ : ℝ, ∃ hH : 0 < H,
      (∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
        ∀ v i, ‖(cubicShellSection p (cubicShellScale K Z) v).coordinates i‖ ≤ H*cubicShellScale K Z) ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, ∀ hz : 1 ≤ Z,
      ∀ (u : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P), (∀ l, |u l| ≤ 1) →
      let G := β.body (cubicBodyCutoff K Z ρ)
      let A := fun g => if hg : g ∈ G then
        (cubicBetaBody_support_finite q β (cubicSmallWindow K d) (cubicSmallWindow_compact d hw.det)
          H hH Z ρ hz g hg).toFinset else ∅
      (∫⁻ g in G, ENNReal.ofReal |cubicShellFullSum a S k Ω u t q d Z g (A g) -
          cubicShellHaarMain a S k Ω u t d Z| ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M * Z^(5/6-δ/512/192)) := by
  obtain ⟨H,L,hH,hbox',hL,hdisc⟩ := cubicShellTruncated_discrepancy_support hBW hInv a S k hk q β d δ
    hw.det hδ hsmall Ω hΩ
  obtain ⟨M,Z₀,hM,hZ₀,htail⟩ := cubicShellTail_powerSaving hBW.basic hA hC hst hP negative h hInv
    hs C hf a S hS k q β Ω d δ ρ hw.det hδ hδ' hρ hρ'
  let V := cubicArchHaarMeasure K β.F
  let R := cubicArchScale K d * bodyShellBound a 1 * bodyRecordPenalty S 1
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (cubicArchScale_nonneg _) (bodyShellBound_pos a 1 zero_lt_one).le)
    (bodyRecordPenalty_nonneg S 1 zero_lt_one)
  refine ⟨H,M+(L+R)*V.toReal,Z₀,hH,hbox',by positivity,hZ₀,?_⟩
  intro Z hZ hz u t hu G A
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  let e := 5/6-δ/512/192
  let L' := (L+R)*Z^e
  have hL' : 0 ≤ L' := by unfold L'; positivity
  let err := fun g => ∑ x ∈ A g, cubicBodyError a k (cubicShellWindowGraph Ω d) u
    (fun l => cubicShellParams a Z g (t l)) q S (Z^δ) x
  have hp (g) (hg : g ∈ G) :
      ENNReal.ofReal |cubicShellFullSum a S k Ω u t q d Z g (A g) -
        cubicShellHaarMain a S k Ω u t d Z| ≤ err g + ENNReal.ofReal L' := by
    let W := cubicShellFullSum a S k Ω u t q d Z g (A g)
    let T := ∑ x ∈ A g, cubicBodyTruncated a S k (cubicShellWindowGraph Ω d) u
      (fun l => cubicShellParams a Z g (t l)) q (Z^δ) x
    let J := cubicBodyCylinderMain a S k (cubicShellWindowGraph Ω d) u
      (fun l => cubicShellParams a Z g (t l)) q (Z^δ)
    let N := cubicShellHaarMain a S k Ω u t d Z
    have hT : |T-J| ≤ L*Z^(5/6-cubicLatticeSaving K/2) := by
      unfold T A
      rw [dite_eq_left hg]
      exact hdisc Z ρ hz hρ.le hbox g hg u t hu
    have hJ : |J-N| ≤ R*Z^(5/6-δ/48:ℝ) := by
      rw [abs_sub_comm]
      exact cubicShellCylinderMain_haar_tail a S k Ω u t hInv hs hS hk hΩ hu hw hd ha δ Z hz' q g
    have he : |T-N| ≤ L' := by
      refine (abs_sub_le _ J _).trans ((add_le_add hT hJ).trans ?_)
      unfold L' e
      rw [add_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz ?_) hL)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz ?_) hR)
      · have hδ₀ : δ ≤ δ*(2*k*10+3:ℕ) := le_mul_of_one_le_right hδ.le (by exact_mod_cast (by omega : 1 ≤ 2*k*10+3))
        linarith
      · linarith
    refine (ENNReal.ofReal_le_ofReal (abs_sub_le W T N)).trans (ENNReal.ofReal_add_le.trans ?_)
    exact add_le_add (cubicShellFullSum_error a S k Ω u t q d Z (Z^δ) g (A g)) (ENNReal.ofReal_le_ofReal he)
  refine (setLIntegral_mono' (β.body_measurable _) hp).trans ?_
  rw [lintegral_add_right _ measurable_const,setLIntegral_const]
  have ht := htail Z hZ (fun _ => u) (fun _ => t) A (fun _ => hu)
  have hm : cubicArchHaarMeasure K G ≤ V := measure_mono Set.inter_subset_left
  refine (add_le_add ht (mul_le_mul' le_rfl hm)).trans_eq ?_
  rw [←ENNReal.ofReal_toReal (show V ≠ ⊤ from β.finite),←ENNReal.ofReal_mul hL',
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  unfold L' e
  congr 1
  ring

end SelmerRank.CubicPoint
