import SelmerRank.DiscriminantHeightSieve
import SelmerRank.QuarticHomogeneousData
import SelmerRank.QuadricHomogeneousData
import SelmerRank.TernaryCubicDiscriminantNormalization
import SelmerRank.PfaffianLocalSeries

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticDeltaStar_badIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/24:ℝ)*
      representationIdealMass quarticDeltaStarData.badMass I) := by
  exact_mod_cast quarticDeltaStarData.badIdealSeries_summable (K:=K) (by decide) (by decide)

theorem quadricDeltaStar_badIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/96:ℝ)*
      representationIdealMass quadricDeltaStarData.badMass I) := by
  exact_mod_cast quadricDeltaStarData.badIdealSeries_summable (K:=K) (by decide) (by decide)

theorem quartic_largeBadIdeal_point_bound (b ρ : ℝ) (hb : 0<b) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Z≥Z₀,
      ((quarticDeltaStarData.largeBadIdealBox (K:=K)
        (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤C*Z^(5/6-b/48) := by
  norm_num at hb' hρ' ⊢
  have h := quarticDeltaStarData.largeBadIdealBox_height_bound (K:=K) (by decide) (by decide) b ρ hb
    (by norm_num; exact hb') hρ (by norm_num; exact hρ')
  norm_num at h ⊢
  exact h

theorem ternaryCubic_largeBadIdeal_point_bound (b ρ : ℝ) (hb : 0<b) (hb' : b<1/36)
    (hρ : 0<ρ) (hρ' : 10*ρ<b/96) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Z≥Z₀,
      ((ternaryCubicDeltaStarData.largeBadIdealBox (K:=K)
        (Z^((1/12+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤C*Z^(5/6-b/96) := by
  have h := ternaryCubicDeltaStarData.largeBadIdealBox_height_bound (K:=K) (by decide) (by decide) b ρ hb
    (by norm_num; exact hb') hρ (by norm_num; exact hρ')
  norm_num at h ⊢
  exact h

theorem quadric_largeBadIdeal_point_bound (b ρ : ℝ) (hb : 0<b) (hb' : b<1/72)
    (hρ : 0<ρ) (hρ' : 20*ρ<b/192) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Z≥Z₀,
      ((quadricDeltaStarData.largeBadIdealBox (K:=K)
        (Z^((1/24+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤C*Z^(5/6-b/192) := by
  have h := quadricDeltaStarData.largeBadIdealBox_height_bound (K:=K) (by decide) (by decide) b ρ hb
    (by norm_num; exact hb') hρ (by norm_num; exact hρ')
  norm_num at h ⊢
  exact h

theorem pfaffian_largeBadIdeal_point_bound (hf : FisherPfaffianDiscriminantInput)
    (b ρ : ℝ) (hb : 0<b) (hb' : b<1/180) (hρ : 0<ρ) (hρ' : 50*ρ<b/480) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Z≥Z₀,
      (((pfaffianScaledDiscriminantData hf).largeBadIdealBox (K:=K)
        (Z^((1/60+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤C*Z^(5/6-b/480) := by
  have h := (pfaffianScaledDiscriminantData hf).largeBadIdealBox_height_bound (K:=K) (by decide) (by decide) b ρ hb
    (by norm_num; exact hb') hρ (by norm_num; exact hρ')
  norm_num at h ⊢
  exact h

end SelmerRank
