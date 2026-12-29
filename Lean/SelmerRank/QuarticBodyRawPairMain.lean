import SelmerRank.QuarticBodyHaarMain
import SelmerRank.QuarticConductorReal
import SelmerRank.QuarticConductorAverage

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticArchChart QuarticDescent
variable {K : Type} [Field K] [NumberField K]

def quarticBodyPairScale (K : Type) [Field K] [NumberField K] : ℝ :=
  bodyArchScale K * ((∏' v : FinitePrime K,quarticLocalPushforwardFactor v) * baseCovolume K)

theorem quarticBodyPairScale_pos : 0<quarticBodyPairScale K :=
  mul_pos bodyArchScale_pos (mul_pos quarticLocalPushforwardFactor_product.2 baseCovolume_pos)

theorem quarticBodyPairScale_eq :
    quarticBodyPairScale K =
      (archStandardMass K).toReal * (1536:ℝ)^Module.finrank ℚ K *
        (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) /
          (ZLattice.covolume (mixedEmbedding.integerLattice K))^3 := by
  have h := (integerLattice_covolume_pos (K:=K)).ne'
  rw [quarticBodyPairScale,bodyArchScale,baseCovolume]
  field_simp

def quarticBodyHaarError (a : IntegralContent K) : ℝ :=
  bodyArchScale K * bodyShellBound a 1 * bodyRecordPenalty a 1

theorem quarticBodyHaarError_nonneg (a : IntegralContent K) : 0≤quarticBodyHaarError a :=
  mul_nonneg (mul_pos bodyArchScale_pos (bodyShellBound_pos a 1 zero_lt_one)).le
    (bodyRecordPenalty_nonneg a 1 zero_lt_one)

def quarticBodyRawPairMain (hC : LocalConductorInput K) (X Z : ℝ) : ℝ :=
  quarticBodyPairScale K * (rawPairVolume hC X (2*Z) - rawPairVolume hC X Z)

variable (a : IntegralContent K) (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (c : ℕ)
    (hc : quarticConductorPrecision a hC hS hP≤c)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
include hc hI hM

theorem quarticConductorBodyMain_eq (X Z : ℝ) (hZ : 0<Z) :
    bodyHaarMain a c quarticConductorCutGraph (fun _=>1)
      (quarticConductorParameter a hC c X) Z=quarticBodyRawPairMain hC X Z := by
  rw [bodyHaarMain,quarticBodyRawPairMain,quarticBodyPairScale,mul_assoc]
  simp only [one_mul]
  exact congrArg (bodyArchScale K * ·) (quarticConductorShell_real a hC hS hP c hc X Z hZ hI hM)

/-- Restoring the signed-record Haar tail gives a main term independent of the class,
translation, content and precision. The bound is uniform in the conductor threshold. -/
theorem quarticConductorCylinder_raw (X Z δ : ℝ) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    |quarticBodyCylinderMain a (quarticWeightExceptionalPlaces a) c quarticConductorCutGraph
      (fun _=>1) (quarticConductorParameter a hC c X) (Z^δ) Z hZ q g -
      quarticBodyRawPairMain hC X Z| ≤ quarticBodyHaarError a * Z^(5/6-δ/24:ℝ) := by
  rw [←quarticConductorBodyMain_eq a hC hS hP c hc hI hM X Z hZ,
    quarticBodyHaarError,←bodyHaarError_power a Z δ hZ]
  exact quarticBodyCylinderMain_haar_tail a c quarticConductorCutGraph (fun _=>1)
    (quarticConductorParameter a hC c X) ((quarticConductorPrecision_ge a hC hS hP).trans hc)
    quarticConductorCutGraph_definable (fun _=>by simp) _ _ (Real.rpow_pos_of_pos hZ _) hZ q g

theorem quarticConductorRaw_average (hBW : BarroeroWidmerProjectionInput) (B δ : ℝ)
    (hd : 0<δ) (hsmall : δ*(2*c*5+3:ℕ)<quarticLatticeSaving K/2) :
    let μ := quarticArchHaarMeasure K
    ∃ C : ℝ,0≤C ∧ ∀ (X : ℝ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1≤Z)
      (G : Set (QuarticArchGroup K)),NullMeasurableSet G μ →
      (∀ g∈G,∃ ρ,0≤ρ ∧ 5*ρ≤quarticLatticeSaving K ∧ quarticArchGrowth g B Z ρ) →
      (∫⁻ g in G,ENNReal.ofReal |quarticBodySigned hC X a Z (zero_lt_one.trans_le hZ)
          (fun _=>1) q g - quarticBodyRawPairMain hC X Z| ∂μ) ≤
        (∫⁻ g in G,ENNReal.ofReal (quarticBodyExceptionMass a Z (zero_lt_one.trans_le hZ) q g) ∂μ) +
          (∫⁻ g in G,∑ x∈quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
            quarticBodyPointError a c quarticConductorCutGraph (fun _=>1)
              (quarticConductorParameter a hC c X) (Z^δ) q x ∂μ) +
          ENNReal.ofReal (C*Z^(5/6-δ/24:ℝ))*μ G := by
  intro μ
  obtain ⟨C,hC',h⟩ := quarticConductor_comparison a hC hS hP c hc hBW B δ hd hsmall
  have hE := quarticBodyHaarError_nonneg a
  refine ⟨C+quarticBodyHaarError a,add_nonneg hC' hE,?_⟩
  intro X q Z hZ G hG hg
  let hp := zero_lt_one.trans_le hZ
  have he : δ/24≤quarticLatticeSaving K/2 := by
    calc
      _ ≤ δ := by linarith
      _ ≤ δ*(2*c*5+3:ℕ) := le_mul_of_one_le_right hd.le (by norm_cast;omega)
      _ ≤ _ := hsmall.le
  have hpow := Real.rpow_le_rpow_of_exponent_le hZ (sub_le_sub_left he (5/6:ℝ))
  rw [←lintegral_add_left (quarticBodyExceptionMass_measurable a Z hp q),
    ←setLIntegral_const,←lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hG] with g hmem
  obtain ⟨ρ,hρ,hs,hb⟩ := hg g hmem
  let R := quarticBodyCylinderMain a (quarticWeightExceptionalPlaces a) c quarticConductorCutGraph
    (fun _=>1) (quarticConductorParameter a hC c X) (Z^δ) Z hp q g
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ R _)).trans
  apply ENNReal.ofReal_add_le.trans
  have hh := h X q Z hZ g ρ hρ hs hb
  have hh' := quarticConductorCylinder_raw a hC hS hP c hc hI hM X Z δ hp q g
  apply (add_le_add hh (ENNReal.ofReal_le_ofReal hh')).trans
  rw [add_assoc _ (ENNReal.ofReal _),←ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hpow hC') le_rfl))

end SelmerRank.QuarticPoint
