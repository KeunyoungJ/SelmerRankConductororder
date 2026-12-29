import SelmerRank.DiscSquareHaar
import SelmerRank.CentralErrorExponents

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawDiscSquare_discrepancy (hBW : BarroeroWidmerInput)
    (a : IntegralContent K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (s : RealPlaces K → Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z W Y : ℝ, 1 ≤ Z → 1 ≤ Y →
      |(∑ J ∈ negativeCutoff K Y, rawDiscSquareTerm C J a Z W s) -
        (∑ J ∈ negativeCutoff K Y, discSquareHaar S J) *
          (cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K)| ≤
        B*Z^(5/6-latticeSaving K)*Y^6 := by
  obtain ⟨D,hD,hd⟩ := rawCylinderDiscrepancy hBW a s
  obtain ⟨B,hB,hcount⟩ := negativeCutoff_card (K:=K)
  let M := excessNorm (cylinderModulus C)
  refine ⟨D*B*M^2,by positivity,?_⟩
  intro Z W Y hZ hY
  let T := negativeCutoff K Y
  let V := cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K
  let e := 5/6-latticeSaving K
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ J ∈ T, D*Z^e*(M*Y^2)^2 := by
      apply Finset.sum_le_sum
      intro J hJ
      by_cases hj : Disjoint S J
      · rw [rawDiscSquareTerm,discSquareHaar_eq,ite_eq_left hj,ite_eq_left hj,mul_assoc,← mul_sub,abs_mul,abs_pow]
        norm_num
        have hh := hd (S∪J) (discSquareCylinder C J) Z W hZ
        rw [discSquareCylinder_mass C J hj,discSquareCylinder_norm C J hj] at hh
        have hm : (∏ v ∈ J, (localPairHaar v).real (rawDiscTail v 2))*V =
            cylinderMass C*(∏ v ∈ J, (localPairHaar v).real (rawDiscTail v 2))*
              volume.real (archSignedCut Z W s)/baseCovolume K := by
          dsimp [V]
          ring
        rw [hm]
        apply hh.trans
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (excessNorm_one_le (cylinderModulus C))) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (primeSetNorm_pos J).le ((mem_negativeCutoff Y J).mp hJ) 2)
            (zero_le_one.trans (excessNorm_one_le (cylinderModulus C)))) 2) (by positivity)
      · rw [rawDiscSquareTerm,discSquareHaar_eq,ite_eq_right hj,ite_eq_right hj,zero_mul,sub_self,abs_zero]
        positivity
    _ = (D*Z^e*(M*Y^2)^2)*(T.card:ℝ) := by simp [mul_comm]
    _ ≤ (D*Z^e*(M*Y^2)^2)*(B*Y^2) := mul_le_mul_of_nonneg_left (hcount Y hY) (by positivity)
    _ = _ := by dsimp [e]; ring

def squareFreeVolume {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (Z W : ℝ) (s : RealPlaces K → Bool) : ℝ :=
  (∏' v : FinitePrime K, (1-discSquareMass S v))*
    (cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K)

theorem archSignedCut_real_le_shell (Z W : ℝ) (hZ : 0 < Z) (s : RealPlaces K → Bool) :
    volume.real (archSignedCut Z W s) ≤ Z^(5/6:ℝ)*(shapeMeasure K univ).toReal :=
  (measureReal_mono (show archSignedCut Z W s ⊆ archConductorCut Z W from inter_subset_left)
    (archConductorCut_finite Z W hZ).ne).trans (archConductorCut_real_le_shell Z W hZ)

theorem rawSquareFreeOutside_estimate (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (C : LocalCylinderData S) (s : RealPlaces K → Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z W : ℝ, 1 ≤ Z →
      |((rawSquareFreeOutside C a Z W s).card : ℝ) - squareFreeVolume C Z W s| ≤
      B*Z^(5/6-sieveEta K/104) := by
  let b := sieveEta K
  have hb : 0 < b := sieveEta_pos
  have hw : wildPlaces K ⊆ S := fun _ hv => hS (Finset.mem_union_left _ hv)
  obtain ⟨A,hA₀,h₁⟩ := rawSquareFreeOutside_truncation hA hC a S hS b hb
  obtain ⟨D,hD,h₂⟩ := rawDiscSquare_discrepancy hBW a C s
  obtain ⟨E,hE,h₃⟩ := discSquareHaar_truncation S hw
  let L := max 1 (orderProduct (recordFixedOrder a S))
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ := zero_lt_one.trans_le hL
  let F := (shapeMeasure K univ).toReal/baseCovolume K
  have hc := baseCovolume_pos (K:=K)
  have hF : 0 ≤ F := div_nonneg ENNReal.toReal_nonneg hc.le
  refine ⟨A+D*L^6+E*F,by positivity,?_⟩
  intro Z W hZ
  let Y := L*Z^b
  have hz := zero_lt_one.trans_le hZ
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hZ hb.le)
  have hYL : orderProduct (recordFixedOrder a S)*Z^b ≤ Y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.le _)
  let T := ∑ J ∈ negativeCutoff K Y, rawDiscSquareTerm C J a Z W s
  let V := cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K
  let U := (∑ J ∈ negativeCutoff K Y, discSquareHaar S J)*V
  let P := Z^(5/6-b/104)
  let N := ((rawSquareFreeOutside C a Z W s).card:ℝ)
  have hNT : |N-T| ≤ A*P := h₁ C Z W s hZ Y hYL
  have hTU : |T-U| ≤ D*L^6*P := by
    apply (h₂ Z W Y hZ hY).trans
    dsimp [Y,P]
    rw [mul_pow,← Real.rpow_mul_natCast hz.le]
    push_cast
    rw [show D*Z^(5/6-latticeSaving K)*(L^6*Z^(b*6)) =
      D*L^6*(Z^(5/6-latticeSaving K)*Z^(b*6)) by ring,← Real.rpow_add hz]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hZ
    have he : latticeSaving K = 64*b := by dsimp [b,sieveEta]; ring
    rw [he]
    linarith
  have hV : 0 ≤ V := div_nonneg (mul_nonneg (cylinderMass_nonneg C) measureReal_nonneg) hc.le
  have hV' : V ≤ F*Z^(5/6:ℝ) := by
    dsimp [V,F]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    calc
      _ ≤ volume.real (archSignedCut Z W s) := mul_le_of_le_one_left measureReal_nonneg (cylinderMass_le_one C)
      _ ≤ _ := (archSignedCut_real_le_shell Z W hz s).trans_eq (mul_comm _ _)
  have hUV : |U-squareFreeVolume C Z W s| ≤ E*F*P := by
    unfold U squareFreeVolume
    change |(∑ J ∈ negativeCutoff K Y, discSquareHaar S J)*V -
      (∏' v : FinitePrime K, (1-discSquareMass S v))*V| ≤ _
    rw [← sub_mul,abs_mul,abs_of_nonneg hV]
    have hY' : Z^b ≤ Y := le_mul_of_one_le_left (by positivity) hL
    have hy : 0 < Y := zero_lt_one.trans_le hY
    calc
      _ ≤ (E/Y^(1/2:ℝ))*(F*Z^(5/6:ℝ)) := mul_le_mul (h₃ Y hY) hV' hV (by positivity)
      _ ≤ (E/(Z^b)^(1/2:ℝ))*(F*Z^(5/6:ℝ)) := by
        gcongr
      _ = E*F*Z^(5/6-b/2) := by
        rw [← Real.rpow_mul hz.le,Real.rpow_sub hz]
        rw [show b/2 = b*(1/2) by ring]
        ring
      _ ≤ E*F*P := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
  change |N-squareFreeVolume C Z W s| ≤ (A+D*L^6+E*F)*P
  rw [show N-squareFreeVolume C Z W s = (N-T)+((T-U)+(U-squareFreeVolume C Z W s)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
    ((add_le_add hNT (add_le_add hTU hUV)).trans_eq (by ring))

end SelmerRank
