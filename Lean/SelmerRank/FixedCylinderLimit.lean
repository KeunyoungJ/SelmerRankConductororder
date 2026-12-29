import SelmerRank.NegativeDiscrepancy

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def fixedCylinderMass (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S) : ℝ :=
  cylinderMass C*(∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0)

theorem fixedCylinder_limit_scaled (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S)
    (a : IntegralContent K) (s : RealPlaces K → Bool) (W : ℝ) :
    Tendsto (fun Z : ℝ => ((rawOutsideGoodSet hC C a Z (Z*W) s).card:ℝ)/Z^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K)) := by
  let η := sieveEta K
  have hη : 0 < η := sieveEta_pos
  have hηe : latticeSaving K = 64*η := by dsimp [η,sieveEta]; ring
  obtain ⟨B,hB,hb⟩ := rawNegativeTruncation hA hC (r:=1+η/8) (by linarith)
  obtain ⟨D,hD,hd⟩ := negativeDiscrepancy hBW hC hSt C hS a s
  let Y : ℝ → ℝ := fun Z => Z^η
  let A : ℝ → ℝ := fun Z => ((rawOutsideGoodSet hC C a Z (Z*W) s).card:ℝ)
  let Q := cylinderMass C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K
  let F : ℝ → ℝ := fun Z => Q*(∑ J ∈ negativeCutoff K (Y Z), negativeHaar hC S J)
  let T : ℝ → ℝ := fun Z => ∑ J ∈ negativeCutoff K (Y Z), rawNegativeTerm hC C hS J a Z (Z*W) s
  have hY : Tendsto Y atTop atTop := tendsto_rpow_atTop hη
  have hF := ((negativeHaar_limit hC hSt S).comp hY).const_mul Q
  have hF' : Tendsto F atTop (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut (1:ℝ) W s)/baseCovolume K)) := by
    change Tendsto F atTop (𝓝 (Q*(∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0))) at hF
    convert hF using 1
    unfold Q fixedCylinderMass
    ring
  have herr : Tendsto (fun Z : ℝ => A Z/Z^(5/6:ℝ)-F Z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun Z : ℝ => B*Z^(-(3*η/8))+D*Z^(-(50*η))) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        (((tendsto_rpow_neg_atTop (show 0 < 3*η/8 by positivity)).const_mul B).add
          ((tendsto_rpow_neg_atTop (show 0 < 50*η by positivity)).const_mul D))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Z hZ
    have hz := zero_lt_one.trans_le hZ
    have hy : 1 ≤ Y Z := Real.one_le_rpow hZ hη.le
    have h₁ := hb S C hS a Z (Z*W) (Y Z) s hz hy
    have h₂ := hd Z (Z*W) (Y Z) hZ hy
    have hv : volume.real (archSignedCut Z (Z*W) s) =
        Z^(5/6:ℝ)*volume.real (archSignedCut 1 W s) := by
      have hh := archSignedCut_scale 1 W Z hz s
      rw [mul_one] at hh
      rw [Measure.real_def,hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hz.le _),Measure.real_def]
    rw [hv] at h₂
    have h₂' : |T Z-Z^(5/6:ℝ)*F Z| ≤ D*Z^(5/6-latticeSaving K)*(Y Z)^14 := by
      convert h₂ using 1
      congr 1
      dsimp [T,F,Q]
      ring
    have h₁' : |A Z-T Z| ≤ B*Z^(1+η/8-1/6)/(Y Z)^(1/2:ℝ) := h₁
    have he : ‖A Z/Z^(5/6:ℝ)-F Z‖ = |(A Z-T Z)+(T Z-Z^(5/6:ℝ)*F Z)|/Z^(5/6:ℝ) := by
      have hh : A Z/Z^(5/6:ℝ)-F Z = ((A Z-T Z)+(T Z-Z^(5/6:ℝ)*F Z))/Z^(5/6:ℝ) := by
        field_simp [Real.rpow_pos_of_pos hz (5/6:ℝ) |>.ne']
        ring
      rw [Real.norm_eq_abs,hh,abs_div,abs_of_pos (Real.rpow_pos_of_pos hz _)]
    rw [he]
    calc
      _ ≤ (|A Z-T Z|+|T Z-Z^(5/6:ℝ)*F Z|)/Z^(5/6:ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ (B*Z^(1+η/8-1/6)/(Y Z)^(1/2:ℝ) + D*Z^(5/6-latticeSaving K)*(Y Z)^14)/Z^(5/6:ℝ) :=
        div_le_div_of_nonneg_right (add_le_add h₁' h₂') (by positivity)
      _ = _ := by
        rw [add_div]
        congr 1
        · dsimp [Y]
          rw [div_div,mul_div_assoc,← Real.rpow_mul hz.le,← Real.rpow_add hz,← Real.rpow_sub hz]
          congr 2
          ring
        · dsimp [Y]
          rw [mul_assoc,mul_div_assoc,← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz,← Real.rpow_sub hz]
          congr 2
          push_cast
          rw [hηe]
          ring
  have hh := herr.add hF'
  simpa only [zero_add,sub_add_cancel] using hh

theorem fixedCylinder_limit (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S)
    (a : IntegralContent K) (s : RealPlaces K → Bool) (L W : ℝ) (hL : 0 < L) :
    Tendsto (fun X : ℝ => ((rawOutsideGoodSet hC C a (L*X) (W*X) s).card:ℝ)/X^(5/6:ℝ)) atTop
      (𝓝 (fixedCylinderMass hC C*volume.real (archSignedCut L W s)/baseCovolume K)) := by
  have h := ((fixedCylinder_limit_scaled hBW hA hC hSt C hS a s (W/L)).comp
    ((tendsto_const_mul_atTop_of_pos hL).mpr tendsto_id : Tendsto (fun X : ℝ => L*X) atTop atTop)).const_mul (L^(5/6:ℝ))
  have hv : volume.real (archSignedCut L W s) =
      L^(5/6:ℝ)*volume.real (archSignedCut 1 (W/L) s) := by
    have he := archSignedCut_scale 1 (W/L) L hL s
    rw [mul_one, mul_div_cancel₀ W hL.ne'] at he
    rw [Measure.real_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _),Measure.real_def]
  rw [hv]
  have he : L^(5/6:ℝ)*(fixedCylinderMass hC C*volume.real (archSignedCut 1 (W/L) s)/baseCovolume K) =
    fixedCylinderMass hC C*(L^(5/6:ℝ)*volume.real (archSignedCut 1 (W/L) s))/baseCovolume K := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp only [Function.comp_apply]
  rw [show L*X*(W/L) = W*X by field_simp,Real.mul_rpow hL.le hX.le]
  field_simp [Real.rpow_pos_of_pos hL (5/6:ℝ) |>.ne',Real.rpow_pos_of_pos hX (5/6:ℝ) |>.ne']

end SelmerRank
