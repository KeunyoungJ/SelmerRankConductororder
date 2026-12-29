import SelmerRank.SignedVolumeSeries

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem signedVolumeSeries_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (X Z : ℝ) (hZ : 0 < Z) : Summable (signedVolumeTerm hC · X Z) := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => signedVolumeTerm_abs_le hC hS i X Z hZ)
    ((signedSieveWeight_summable hC hS (by norm_num : (0:ℝ) ≤ 0) (by norm_num)).mul_left
      (Z^(5/6:ℝ)*(shapeMeasure K Set.univ).toReal))

theorem signedVolumeSeries_truncation (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z Y : ℝ, 0 < Z → 1 ≤ Y →
      |(∑' i, signedVolumeTerm hC i X Z) - ∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z| ≤
      C*Z^(5/6:ℝ)/Y^(1/2:ℝ) := by
  let M := ∑' i : LocalExponentList K, signedSieveWeight hC (1/2) i
  let V := (shapeMeasure K Set.univ).toReal
  have hM : 0 ≤ M := tsum_nonneg (signedSieveWeight_nonneg hC hS (1/2))
  refine ⟨V*M,by positivity,?_⟩
  intro X Z Y hZ hY
  have hh := signedSieveHaar_error hC hS (r:=1/2) (Y:=Y) (V:=Z^(5/6:ℝ)*V)
    (by norm_num) (by norm_num) hY (by positivity) (fun i => signedVolumeTerm hC i X Z)
    (fun i => signedVolumeTerm_abs_le hC hS i X Z hZ)
  exact hh.trans_eq (by dsimp [M]; ring)

theorem signedVolumeSeries_full_error (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {σ : ℝ} (hσ : (5/6:ℝ) ≤ σ) (hσ' : σ < 1) (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
    |(∑' i, signedVolumeTerm hC i X Z) -
      X^(5/6:ℝ)*(archMoment K (5/6)).toReal*(∏' v : FinitePrime K, weightedLocalFactor hC (5/6) v)| ≤
      Z^(5/6-σ)*X^σ*(archMoment K σ).toReal*(∑' i : LocalExponentList K, signedSieveWeight hC σ i) := by
  let M := X^(5/6:ℝ)*(archMoment K (5/6)).toReal
  let C := Z^(5/6-σ)*X^σ*(archMoment K σ).toReal
  let f : LocalExponentList K → ℝ := fun i => signedVolumeTerm hC i X Z
  let g : LocalExponentList K → ℝ := fun i => M*signedHaarCoefficient hC (5/6) i
  have hf := signedVolumeSeries_summable hC hS X Z hZ
  have hg := ((signedHaarCoefficient_abs_summable hC hS (by norm_num : (0:ℝ)≤5/6) (by norm_num)).of_abs).mul_left M
  have habs (i : LocalExponentList K) : |f i-g i| ≤ C*signedSieveWeight hC σ i :=
    signedVolumeTerm_full_error hC hS i X Z σ hX hZ hσ hσ'
  have hs := (signedSieveWeight_summable hC hS (by linarith : 0 ≤ σ) hσ').mul_left C
  have hsa : Summable (fun i => |f i-g i|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) habs hs
  rw [← signedHaarCoefficient_euler hC hS (by norm_num : (0:ℝ)≤5/6) (by norm_num)]
  change |(∑' i, f i)-M*(∑' i, signedHaarCoefficient hC (5/6) i)| ≤ _
  rw [← tsum_mul_left,← hf.tsum_sub hg]
  calc
    _ ≤ ∑' i, |f i-g i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => f i-g i) (by simpa only [Real.norm_eq_abs] using hsa)
    _ ≤ ∑' i, C*signedSieveWeight hC σ i := Summable.tsum_le_tsum habs hsa hs
    _ = _ := by rw [tsum_mul_left]

def normalizedCentralConstant (hC : LocalConductorInput K) : ℝ :=
  (archMoment K (5/6)).toReal*(∏' v : FinitePrime K, weightedLocalFactor hC (5/6) v)

theorem normalizedCentralConstant_positive (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    0 < normalizedCentralConstant hC :=
  mul_pos (ENNReal.toReal_pos (archMoment_positive (K := K) _).ne'
    (archMoment_finite (K := K) (by norm_num : (0:ℝ)<5/6) (by norm_num)).ne)
      (weightedLocalFactor_product hC hS (by norm_num : (0:ℝ)≤5/6) (by norm_num)).2

theorem signedVolumeSeries_approximation (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {σ : ℝ} (hσ : (5/6:ℝ) ≤ σ) (hσ' : σ < 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ X Z Y : ℝ, 0 < X → 0 < Z → 1 ≤ Y →
      |(∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z) -
        normalizedCentralConstant hC*X^(5/6:ℝ)| ≤
        C₁*Z^(5/6:ℝ)/Y^(1/2:ℝ) + C₂*Z^(5/6-σ)*X^σ := by
  obtain ⟨B,hB,htr⟩ := signedVolumeSeries_truncation hC hS
  let C := (archMoment K σ).toReal*(∑' i : LocalExponentList K, signedSieveWeight hC σ i)
  have hC0 : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg (signedSieveWeight_nonneg hC hS σ))
  refine ⟨B,C,hB,hC0,?_⟩
  intro X Z Y hX hZ hY
  let f := ∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z
  let g := ∑' i, signedVolumeTerm hC i X Z
  let h := normalizedCentralConstant hC*X^(5/6:ℝ)
  change |f-h| ≤ _
  rw [show f-h = (f-g)+(g-h) by ring]
  apply (abs_add_le _ _).trans
  have hh := signedVolumeSeries_full_error hC hS hσ hσ' X Z hX hZ
  have he : |g-h| ≤ C*Z^(5/6-σ)*X^σ := by
    change |g - normalizedCentralConstant hC*X^(5/6:ℝ)| ≤ _
    unfold normalizedCentralConstant
    convert hh using 1 <;> dsimp [C,g] <;> ring
  exact add_le_add (by rw [abs_sub_comm]; exact htr X Z Y hZ hY) he

end SelmerRank
