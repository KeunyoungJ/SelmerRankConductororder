import SelmerRank.RawCylinderCount

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped NumberField Classical ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawCylinderDiscrepancy (hBW : BarroeroWidmerInput)
    (a : IntegralContent K) (s : RealPlaces K → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (FinitePrime K)) (D : LocalCylinderData S) (Z W : ℝ), 1 ≤ Z →
      |rawCylinderCount D a Z W s - cylinderMass D * volume.real (archSignedCut Z W s)/baseCovolume K| ≤
          C*Z^(5/6-latticeSaving K)*(excessNorm (cylinderModulus D))^2 := by
  obtain ⟨C,hC0,hBW'⟩ := archSignedLatticeDiscrepancy hBW a s
  let e := 5/6-latticeSaving K
  have ha : 1 ≤ excessNorm a := excessNorm_one_le a
  have ha0 : 0 < excessNorm a := zero_lt_one.trans_le ha
  refine ⟨C*((excessNorm a)^12)^e,by positivity,?_⟩
  intro S D Z W hZ
  let m := cylinderModulus D
  let R := cylinderTuples D
  have hm : 0 < excessNorm m := zero_lt_one.trans_le (excessNorm_one_le m)
  let V := volume.real (archSignedCut (K := K) Z W s)
  let Q := V/((excessNorm m)^2*baseCovolume K)
  have hres (r : CylinderTuple D) :
      |((rawCylinderResidueSet D a r Z W s).card:ℝ)-Q| ≤ C*((excessNorm a)^12)^e*Z^e := by
    obtain ⟨t,he⟩ := cylinderLatticeSet_card D a r ((excessNorm a)^12*Z) ((excessNorm a)^12*W) s
    have h := hBW' ((excessNorm a)^12*Z) ((excessNorm a)^12*W) t m
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hZ)
    unfold latticeDiscrepancy at h
    rw [archSignedFamily_volume,archSignedVolume_normalization,Real.mul_rpow (by positivity) (zero_le_one.trans hZ)] at h
    rw [rawCylinderResidueSet_card,he]
    change _ ≤ C*((excessNorm a)^12)^e*Z^e
    simpa only [Set.mem_ofPred_eq,Q,baseCovolume,V,e,m,mul_assoc] using h
  have hmain : (R.card:ℝ)*Q = cylinderMass D*V/baseCovolume K := by
    rw [cylinderTuples_card]
    unfold Q baseCovolume
    change (excessNorm m)^2*cylinderMass D*(V/((excessNorm m)^2*(ZLattice.covolume
      (mixedEmbedding.integerLattice K))^2)) = _
    field_simp [hm.ne',(integerLattice_covolume_pos (K:=K)).ne']
  have hcard : (R.card:ℝ) ≤ (excessNorm m)^2 := by
    rw [cylinderTuples_card]
    exact mul_le_of_le_one_right (by positivity) (cylinderMass_le_one D)
  change |(∑ r ∈ R, ((rawCylinderResidueSet D a r Z W s).card:ℝ))-
    cylinderMass D*V/baseCovolume K| ≤ _
  rw [← hmain,← show (∑ _ ∈ R, Q) = (R.card:ℝ)*Q by simp,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ R, C*((excessNorm a)^12)^e*Z^e :=
      Finset.sum_le_sum fun r _ => hres r
    _ = (C*((excessNorm a)^12)^e*Z^e)*(R.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

end SelmerRank
