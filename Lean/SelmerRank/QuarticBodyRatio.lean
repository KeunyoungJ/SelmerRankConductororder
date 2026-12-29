import SelmerRank.QuarticBodyRawPairMain
import SelmerRank.QuarticBetaSiegelTruncation
import SelmerRank.QuarticHaarConstant

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open QuarticArchChart QuarticPGLChart
variable {K : Type} [Field K] [NumberField K]

def quarticBodyRatio (F : QuarticAdelicClass K→Set (QuarticArchGroup K)) : ℝ :=
  ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
    ((∑' q : QuarticAdelicClass K,(quarticArchHaarMeasure K).real (F q)) * quarticBodyPairScale K)

theorem quarticBodyRatio_normalize (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hC : LocalConductorInput K) (X Z : ℝ) :
    ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
      (∑' q : QuarticAdelicClass K,(quarticArchHaarMeasure K).real (F q) *
        quarticBodyRawPairMain hC X Z)=
    quarticBodyRatio F * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) := by
  rw [tsum_mul_right,quarticBodyRawPairMain,quarticBodyRatio]
  ring

theorem quarticBodyRatio_pos (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hfin : ∀ q,quarticArchHaarMeasure K (F q)≠⊤) :
    0<quarticBodyRatio F := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  obtain ⟨q,_,_,_⟩ := quarticAdelicBeta_cover (K:=K) 1
  let : Countable (quarticBetaArchGroup q) := quarticBetaArchGroup_countable q
  have hq : quarticArchHaarMeasure K (F q)≠0 := (hF q).measure_ne_zero (NeZero.ne _)
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  rw [quarticBodyRatio,tsum_fintype]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hw hw'))
    (mul_pos ?_ quarticBodyPairScale_pos)
  exact Finset.sum_pos' (fun _ _=>measureReal_nonneg)
    ⟨q,Finset.mem_univ _,ENNReal.toReal_pos hq (hfin q)⟩

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper completionCharZero mixedPlaceVolume_haar

def quarticBodyChartHaar (K : Type) [Field K] [NumberField K] : Measure (QuarticArchGroup K) :=
  Measure.map archChart (archWeight (K:=K) mixedPlaceVolume)

def quarticBodyCanonicalRatio (K : Type) [Field K] [NumberField K] : ℝ :=
  (∑' q : QuarticAdelicClass K,
    (MeasureTheory.covolume (quarticBetaArchGroup q) (QuarticArchGroup K)
      (quarticBodyChartHaar K)).toReal) *
    (∏' v : FinitePrime K,(1-(primeNorm v)⁻¹^2)) /
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^3

theorem quarticBodyRatio_chart (F : QuarticAdelicClass K→Set (QuarticArchGroup K)) :
    quarticBodyRatio F =
      (∑' q : QuarticAdelicClass K,(quarticBodyChartHaar K).real (F q)) *
        (∏' v : FinitePrime K,(1-(primeNorm v)⁻¹^2)) /
          (ZLattice.covolume (mixedEmbedding.integerLattice K))^3 := by
  obtain ⟨C,_,_,hC,hm,_⟩ := archStandardMass_spec (K:=K)
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  have hw₀ := (ENNReal.toReal_pos hw hw').ne'
  have hs (q : QuarticAdelicClass K) : (quarticBodyChartHaar K).real (F q)=
      C.toReal * (quarticArchHaarMeasure K).real (F q) := by
    rw [Measure.real_def,quarticBodyChartHaar,hC,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    rfl
  simp_rw [hs]
  rw [tsum_mul_left,←quarticHaarFactor_global K,quarticBodyRatio,quarticBodyPairScale_eq,
    hm,ENNReal.toReal_mul,Measure.real_def]
  field_simp

theorem quarticBodyRatio_canonical (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    quarticBodyRatio F=quarticBodyCanonicalRatio K := by
  rw [quarticBodyRatio_chart,quarticBodyCanonicalRatio]
  congr 2
  apply tsum_congr
  intro q
  let : Countable (quarticBetaArchGroup q) := quarticBetaArchGroup_countable q
  obtain ⟨C,_,_,hC,_⟩ := archStandardMass_spec (K:=K)
  rw [quarticBodyChartHaar,hC,Measure.real_def]
  have hfd : IsFundamentalDomain (quarticBetaArchGroup q) (F q) (C • quarticArchHaarMeasure K) :=
    (hF q).mono Measure.smul_absolutelyContinuous
  rw [hfd.covolume_eq_volume]

theorem quarticBodyRatio_independent (F G : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hG : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (G q) (quarticArchHaarMeasure K)) :
    quarticBodyRatio F=quarticBodyRatio G :=
  (quarticBodyRatio_canonical F hF).trans (quarticBodyRatio_canonical G hG).symm

theorem quarticBodyCanonicalRatio_pos (hO : QuarticOrrSiegelCoverInput K) :
    0<quarticBodyCanonicalRatio K := by
  choose F _ hF hf _ using quarticBetaArchGroup_truncation hO
  rw [←quarticBodyRatio_canonical F hF]
  exact quarticBodyRatio_pos F hF hf

theorem quarticBodyRatio_integral (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hC : LocalConductorInput K) (X Z : ℝ) :
    ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
      (∑' q : QuarticAdelicClass K,
        ∫ _ in F q, quarticBodyRawPairMain hC X Z ∂quarticArchHaarMeasure K)=
    quarticBodyCanonicalRatio K * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z) := by
  simp_rw [setIntegral_const,smul_eq_mul]
  rw [quarticBodyRatio_normalize,quarticBodyRatio_canonical F hF]

end SelmerRank.QuarticPoint
