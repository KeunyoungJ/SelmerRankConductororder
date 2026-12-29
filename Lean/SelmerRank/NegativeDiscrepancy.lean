import SelmerRank.RawNegativeCount
import SelmerRank.NegativeHaar
import SelmerRank.CentralErrorExponents

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem negativeDiscrepancy (hBW : BarroeroWidmerInput)
    (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    {S : Finset (FinitePrime K)} (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S)
    (a : IntegralContent K) (s : RealPlaces K → Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Z W Y : ℝ, 1 ≤ Z → 1 ≤ Y →
      |(∑ J ∈ negativeCutoff K Y, rawNegativeTerm hC C hS J a Z W s) -
        cylinderMass C*volume.real (archSignedCut Z W s)/baseCovolume K *
        (∑ J ∈ negativeCutoff K Y, negativeHaar hC S J)| ≤
        B*Z^(5/6-latticeSaving K)*Y^14 := by
  obtain ⟨B,hB,hbound⟩ := rawCylinderDiscrepancy hBW a s
  obtain ⟨D,hD,hcount⟩ := negativeCutoff_card (K:=K)
  let M := excessNorm (cylinderModulus C)
  have hM : 0 < M := zero_lt_one.trans_le (excessNorm_one_le _)
  refine ⟨B*D*M^2,by positivity,?_⟩
  intro Z W Y hZ hY
  let V := volume.real (archSignedCut Z W s)
  let e := 5/6-latticeSaving K
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ J ∈ negativeCutoff K Y, B*Z^e*(M*(primeSetNorm J)^6)^2 := by
      apply Finset.sum_le_sum
      intro J _
      by_cases hJ : Disjoint S J
      · rw [rawNegativeTerm,ite_eq_left hJ,negativeHaar,ite_eq_left hJ]
        have h := hbound (S∪J) (negativeCylinder hC C hS J) Z W hZ
        rw [negativeCylinder_norm hC C hS J hJ,negativeCylinder_mass hC hSt C hS J hJ] at h
        have he : (-1:ℝ)^J.card*rawCylinderCount (negativeCylinder hC C hS J) a Z W s -
          cylinderMass C*V/baseCovolume K*((-1:ℝ)^J.card*∏ v ∈ J,sieveNegativeMass hC v) =
          (-1:ℝ)^J.card*(rawCylinderCount (negativeCylinder hC C hS J) a Z W s -
            (cylinderMass C*∏ v ∈ J,sieveNegativeMass hC v)*V/baseCovolume K) := by ring
        change |(-1:ℝ)^J.card*rawCylinderCount _ _ _ _ _ - cylinderMass C*V/baseCovolume K*
          ((-1:ℝ)^J.card*∏ v ∈ J,sieveNegativeMass hC v)| ≤ _
        rw [he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact h
      · rw [rawNegativeTerm,ite_eq_right hJ,negativeHaar,ite_eq_right hJ,mul_zero,sub_zero,abs_zero]
        positivity
    _ ≤ ∑ J ∈ negativeCutoff K Y, B*Z^e*(M*Y^6)^2 := by
      apply Finset.sum_le_sum
      intro J hJ
      gcongr
      · exact (primeSetNorm_pos J).le
      · exact (mem_negativeCutoff Y J).mp hJ
    _ = (B*Z^e*(M*Y^6)^2)*((negativeCutoff K Y).card:ℝ) := by simp [mul_comm]
    _ ≤ (B*Z^e*(M*Y^6)^2)*(D*Y^2) := mul_le_mul_of_nonneg_left (hcount Y hY) (by positivity)
    _ = _ := by dsimp [e]; ring

end SelmerRank
