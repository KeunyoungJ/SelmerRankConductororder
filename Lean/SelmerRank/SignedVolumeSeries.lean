import SelmerRank.SieveResidueTuple
import SelmerRank.ArchVolumeNormalization

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem signedPositiveNorm (i : LocalExponentList K) :
    excessNorm (signedPositiveIdeal i) =
      ∏ v : i.1, primeNorm v.val^(i.2 v) := by
  unfold excessNorm signedPositiveIdeal integralIdealOfOrders
  rw [idealOfOrders_norm _ (signedOrders_cofinite i).1,
    orderProduct_eq_prod _ i.1 (by intro v hv; simp [signedPositiveOrder,hv]),← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro v _
  simp [signedPositiveOrder,v.property,zpow_natCast]

theorem signedHaarCoefficient_factor (hC : LocalConductorInput K) (s : ℝ) (i : LocalExponentList K) :
    signedHaarCoefficient hC s i = (excessNorm (signedPositiveIdeal i))^s*signedHaarCoefficient hC 0 i := by
  rw [signedPositiveNorm,signedHaarCoefficient,signedHaarCoefficient,
    real_rpow_prod _ _ (fun v _ => pow_nonneg (primeNorm_pos v.val).le _),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : i.2 v = 0
  · simp [signedHaarLocal,hv]
  · simp [signedHaarLocal,weightedLocalDensity,hv,← Real.rpow_natCast_mul (primeNorm_pos v.val).le,mul_comm s]

theorem signedHaarCoefficient_zero_eq (hC : LocalConductorInput K) (i : LocalExponentList K) :
    signedHaarCoefficient hC 0 i = (-1:ℝ)^(sieveIndexNegative i).card*signedSieveWeight hC 0 i := by
  unfold signedHaarCoefficient signedSieveWeight
  have he (v : i.1) : signedHaarLocal hC 0 v.val (i.2 v) =
      (if i.2 v = 0 then -1 else 1)*weightedSignedLocal hC 0 v.val (i.2 v) := by
    by_cases hv : i.2 v = 0 <;> simp [signedHaarLocal,weightedSignedLocal,signedLocalMass,weightedLocalDensity,hv]
  simp_rw [he,Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const]
  congr 2
  have h : (Finset.univ.filter fun v : i.1 => i.2 v = 0).card = (sieveIndexNegative i).card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      exact Finset.mem_filter.mpr ⟨v.property,by simpa [signedPositiveOrder,v.property] using (Finset.mem_filter.mp hv).2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro v hv
      let w : i.1 := ⟨v,(Finset.mem_filter.mp hv).1⟩
      exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [signedPositiveOrder,w,w.property] using (Finset.mem_filter.mp hv).2⟩,rfl⟩
  exact h

theorem signedSieveWeight_zero_le_one (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (i : LocalExponentList K) : signedSieveWeight hC 0 i ≤ 1 := by
  unfold signedSieveWeight
  simp only [weightedSignedLocal,zero_mul,Real.rpow_zero,one_mul]
  rw [← show (∏ _ : i.1, (1:ℝ)) = 1 by simp]
  apply Finset.prod_le_prod₀
  · intro v _
    simpa [weightedSignedLocal] using weightedSignedLocal_nonneg hC hS 0 v.val (i.2 v)
  · intro v _
    unfold signedLocalMass
    split_ifs with h
    · exact sub_le_self _ (localDensity_nonneg hC _ _)
    · unfold localDensity
      have h := measureReal_mono (μ := localPairHaar v.val) (subset_univ (localQuotientStratum hC v.val (i.2 v))) (measure_ne_top (localPairHaar v.val) Set.univ)
      rw [probReal_univ] at h
      exact h

theorem archConductorCut_real_le_shell (Z W : ℝ) (hZ : 0 < Z) :
    volume.real (archConductorCut (K := K) Z W) ≤ Z^(5/6:ℝ)*(shapeMeasure K univ).toReal := by
  let := shapeMeasure_finite (K := K)
  apply (measureReal_mono (show archConductorCut (K := K) Z W ⊆ archShell Z univ from
    fun _ hp => ⟨hp.1,hp.2.1,mem_univ _⟩) (by
      rw [archShell_volume Z hZ MeasurableSet.univ]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne)).trans_eq
  rw [Measure.real_def,archShell_volume Z hZ MeasurableSet.univ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hZ.le _)]

theorem archConductorCut_real_error (Z W σ : ℝ) (hZ : 0 < Z) (hW : 0 < W)
    (hσ : (5/6:ℝ) ≤ σ) (hσ' : σ < 1) :
    |volume.real (archConductorCut (K := K) Z W)-W^(5/6:ℝ)*(archMoment K (5/6)).toReal| ≤
      Z^(5/6-σ)*W^σ*(archMoment K σ).toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (archMoment_finite (K := K) (by norm_num : (0:ℝ)<5/6) (by norm_num))).ne
    (archConductorCut_le_full (K := K) Z W hZ hW)
  have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
    ⟨archConductorCut_finite (K := K) Z W hZ,ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (archMoment_finite (K := K) (by linarith) hσ')⟩).ne
    (archConductorCut_full_error (K := K) Z W σ hZ hW hσ)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hW.le _)] at h1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hW.le _),
    ENNReal.toReal_add (archConductorCut_finite (K := K) Z W hZ).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (archMoment_finite (K := K) (by linarith) hσ')).ne,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ Z^(5/6-σ)*W^σ)] at h2
  unfold Measure.real
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

def signedVolumeTerm (hC : LocalConductorInput K) (i : LocalExponentList K) (X Z : ℝ) : ℝ :=
  signedHaarCoefficient hC 0 i * volume.real (archConductorCut (K := K) Z (X*excessNorm (signedPositiveIdeal i)))

theorem signedVolumeTerm_abs_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (i : LocalExponentList K) (X Z : ℝ) (hZ : 0 < Z) :
    |signedVolumeTerm hC i X Z| ≤
      (Z^(5/6:ℝ)*(shapeMeasure K univ).toReal)*signedSieveWeight hC 0 i := by
  unfold signedVolumeTerm
  rw [abs_mul,abs_of_nonneg measureReal_nonneg,mul_comm]
  exact mul_le_mul (archConductorCut_real_le_shell _ _ hZ)
    (signedHaarCoefficient_abs_le hC hS (by norm_num) i) (abs_nonneg _) (by positivity)

theorem signedVolumeTerm_full_error (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (i : LocalExponentList K) (X Z σ : ℝ) (hX : 0 < X) (hZ : 0 < Z)
    (hσ : (5/6:ℝ) ≤ σ) (hσ' : σ < 1) :
    |signedVolumeTerm hC i X Z-
      X^(5/6:ℝ)*(archMoment K (5/6)).toReal*signedHaarCoefficient hC (5/6) i| ≤
      Z^(5/6-σ)*X^σ*(archMoment K σ).toReal*signedSieveWeight hC σ i := by
  let D := excessNorm (signedPositiveIdeal i)
  have hD := zero_lt_one.trans_le (excessNorm_one_le (signedPositiveIdeal i))
  have h := archConductorCut_real_error (K := K) Z (X*D) σ hZ (mul_pos hX hD) hσ hσ'
  rw [signedVolumeTerm,signedHaarCoefficient_factor hC (5/6) i]
  change |signedHaarCoefficient hC 0 i * _ -
    X^(5/6:ℝ)*(archMoment K (5/6)).toReal*(D^(5/6:ℝ)*signedHaarCoefficient hC 0 i)| ≤ _
  rw [show (X^(5/6:ℝ)*(archMoment K (5/6)).toReal*(D^(5/6:ℝ)*signedHaarCoefficient hC 0 i)) =
      signedHaarCoefficient hC 0 i*((X*D)^(5/6:ℝ)*(archMoment K (5/6)).toReal) by
      rw [Real.mul_rpow hX.le hD.le]; ring,← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  rw [Real.mul_rpow hX.le hD.le]
  have he : |signedHaarCoefficient hC 0 i| * D^σ = |signedHaarCoefficient hC σ i| := by
    rw [signedHaarCoefficient_factor hC σ i,abs_mul,abs_of_nonneg (Real.rpow_nonneg hD.le _),mul_comm]
  change |signedHaarCoefficient hC 0 i| * (Z^(5/6-σ)*(X^σ*D^σ)*(archMoment K σ).toReal) ≤ _
  calc
    _ = (Z^(5/6-σ)*X^σ*(archMoment K σ).toReal)*|signedHaarCoefficient hC σ i| := by
      rw [← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (signedHaarCoefficient_abs_le hC hS (by linarith) i) (by positivity)

end SelmerRank
