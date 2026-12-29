import SelmerRank.UniformPairVolume
import SelmerRank.QuarticBodySiegel
import SelmerRank.QuarticBodyRawPairMain
import SelmerRank.QuarticBodyExceptionSaving
import SelmerRank.QuarticBodyRatio
import SelmerRank.QuarticArithmeticShell

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.QuarticComparison
open HomogeneousDiscriminant QuarticDescent QuarticPoint

def UniformShellSaving (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ b D Z₀ : ℝ, 0<b ∧ b<5/6 ∧ 0≤D ∧ 2≤Z₀ ∧
    ∀ X Z : ℝ, 0<X → Z₀≤Z → |f X Z|≤D*Z^b

namespace UniformShellSaving

variable {f g : ℝ → ℝ → ℝ}

theorem zero : UniformShellSaving (fun _ _=>0) := by
  refine ⟨1/2,0,2,by norm_num,by norm_num,le_rfl,le_rfl,?_⟩
  simp

theorem mul (hf : UniformShellSaving f) (c : ℝ) :
    UniformShellSaving (fun X Z=>c*f X Z) := by
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := hf
  refine ⟨b,|c| * D,Z₀,hb,hb',mul_nonneg (abs_nonneg _) hD,hZ₀,?_⟩
  intro X Z hx hz
  simp only [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X Z hx hz) (abs_nonneg _)

theorem add (hf : UniformShellSaving f) (hg : UniformShellSaving g) :
    UniformShellSaving (fun X Z=>f X Z+g X Z) := by
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hh⟩ := hf
  obtain ⟨c,E,Z₁,hc,hc',hE,hZ₁,hi⟩ := hg
  refine ⟨max b c,D+E,max Z₀ Z₁,hb.trans_le (le_max_left _ _),max_lt hb' hc',
    add_nonneg hD hE,hZ₀.trans (le_max_left _ _),?_⟩
  intro X Z hx hz
  obtain ⟨hz₀,hz₁⟩ := max_le_iff.mp hz
  have hZ : 1≤Z := by linarith
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hh X Z hx hz₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (le_max_left _ _)) hD))
    ((hi X Z hx hz₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (le_max_right _ _)) hE)))

theorem sub (hf : UniformShellSaving f) (hg : UniformShellSaving g) :
    UniformShellSaving (fun X Z=>f X Z-g X Z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (h : ∀ i,UniformShellSaving (f i)) :
    UniformShellSaving (fun X Z=> ∑ i ∈ s,f i X Z) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end UniformShellSaving
variable {K : Type} [Field K] [NumberField K]

def rawShellVolume (hC : LocalConductorInput K) (X Z : ℝ) : ℝ :=
  rawPairVolume hC X (2*Z) - rawPairVolume hC X Z

theorem rawPairVolume_abs_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    ∃ B : ℝ, 0≤B ∧ ∀ X Z : ℝ,0<Z → |rawPairVolume hC X Z| ≤ B * Z^(5/6:ℝ) := by
  let W := signedSieveWeight hC 0
  have hs : Summable W := signedSieveWeight_summable hC hS le_rfl zero_lt_one
  have hn : 0 ≤ ∑' i,W i := tsum_nonneg (signedSieveWeight_nonneg hC hS 0)
  let c := (shapeMeasure K Set.univ).toReal
  have hc : 0≤c := ENNReal.toReal_nonneg
  have hL : 0<baseCovolume K := baseCovolume_pos
  refine ⟨(c * ∑' i,W i)/baseCovolume K,by positivity,?_⟩
  intro X Z hZ
  have ht := signedVolumeTerm_abs_le hC hS
  have hb : ∀ i, |signedVolumeTerm hC i X Z| ≤ Z^(5/6:ℝ)*c*W i :=
    fun i=>ht i X Z hZ
  have hu : Summable (fun i=>|signedVolumeTerm hC i X Z|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hb (hs.mul_left _)
  rw [rawPairVolume,abs_div,abs_of_pos hL,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hL.le
  refine (norm_tsum_le_tsum_norm (f:=fun i=>signedVolumeTerm hC i X Z) hu).trans ((hu.tsum_le_tsum hb (hs.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]
  ring

theorem rawShellVolume_abs_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    ∃ B : ℝ, 0≤B ∧ ∀ X Z : ℝ,0<Z → |rawShellVolume hC X Z| ≤ B * Z^(5/6:ℝ) := by
  obtain ⟨B,hB,hb⟩ := rawPairVolume_abs_le hC hS
  refine ⟨B*(2^(5/6:ℝ)+1),by positivity,?_⟩
  intro X Z hZ
  refine (abs_sub _ _).trans ((add_le_add (hb X (2*Z) (by positivity)) (hb X Z hZ)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hZ.le]
  ring

theorem rawShellVolume_sample_saving (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (A : IntegralContent K) :
    UniformShellSaving (fun X Z=>
      ((exactRawSample hC A X (2*Z)).card:ℝ) - (exactRawSample hC A X Z).card -
        rawShellVolume hC X Z) := by
  obtain ⟨B,hB,h⟩ := exactRawSample_uniform_volume hBW hA hC hS hP A
  obtain ⟨hb,hb'⟩ := pairVolumeExponent_bounds (K:=K)
  refine ⟨pairVolumeExponent K,B*(2^(pairVolumeExponent K)+1),2,hb,hb',by positivity,le_rfl,?_⟩
  intro X Z _ hz
  have hZ : 1≤Z := by linarith
  dsimp only [rawShellVolume]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h X (2*Z) (by linarith)) (h X Z hZ)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (zero_le_one.trans hZ)]
  ring

theorem integratedShellError {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (F U : Set G) (hU : MeasurableSet U) (hu : U ⊆ F) (hF : μ F ≠ ⊤)
    (f m : G → ℝ) (v B H T L : ℝ) (hB : 0≤B) (hH : 0≤H) (hT : 0≤T) (hL : 0≤L)
    (hf : IntegrableOn f F μ)
    (hbody : (∫⁻ g in U, ENNReal.ofReal |f g-m g| ∂μ) ≤ ENNReal.ofReal B)
    (hmain : ∀ g∈U,|m g-v|≤H)
    (htally : (∫⁻ g in F \ U, ENNReal.ofReal |f g| ∂μ) ≤ ENNReal.ofReal T)
    (hvol : μ (F \ U) ≤ ENNReal.ofReal L) :
    |(∫ g in F, f g ∂μ) - μ.real F * v| ≤ B + H * μ.real F + (T + |v| * L) := by
  have hb : (∫⁻ g in U, ENNReal.ofReal |f g-v| ∂μ) ≤
      ENNReal.ofReal B + ENNReal.ofReal H * μ F := by
    refine le_trans ?_ (add_le_add hbody (mul_le_mul_right (measure_mono hu) _))
    rw [←setLIntegral_const,←lintegral_add_right _ measurable_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=μ) hU] with g hg
    exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ (m g) _)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hmain g hg))))
  have ht : (∫⁻ g in F \ U, ENNReal.ofReal |f g-v| ∂μ) ≤
      ENNReal.ofReal T + ENNReal.ofReal |v| * ENNReal.ofReal L := by
    refine le_trans ?_ (add_le_add htally (mul_le_mul_right hvol _))
    rw [←setLIntegral_const,←lintegral_add_right _ measurable_const]
    exact lintegral_mono fun g=> (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le
  have hconst : (∫ _g in F, v ∂μ) = μ.real F * v := by rw [setIntegral_const,smul_eq_mul]
  have hreal : 0 ≤ μ.real F := ENNReal.toReal_nonneg
  rw [← hconst,← integral_sub hf (integrableOn_const hF)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [←Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [Real.enorm_eq_ofReal_abs]
  rw [←lintegral_inter_add_sdiff _ F hU,Set.inter_eq_self_of_subset_right hu]
  refine (add_le_add hb ht).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hB (by positivity),
    ENNReal.ofReal_add hT (by positivity),ENNReal.ofReal_mul hH,ENNReal.ofReal_mul (abs_nonneg _),
    measureReal_def,ENNReal.ofReal_toReal hF]

theorem shellError_power (R C H M W η a δ : ℝ)
    (hR : 0≤R) (hC : 0≤C) (hH : 0≤H) (hM : 0≤M) (hW : 0≤W)
    (hη : 0<η) (ha : 0<a) (hδ : 0<δ) :
    ∃ b D : ℝ,0<b ∧ b<5/6 ∧ 0≤D ∧ ∀ Z : ℝ,1≤Z → ∀ v : ℝ, |v| ≤ W * Z^(5/6:ℝ) →
      C*Z^(5/6-1/48:ℝ)+M*Z^(5/6-η)+H*Z^(5/6-a/24)*R+
        (M*Z^(5/6-δ)+|v| * (M*Z^(-δ))) ≤ D*Z^b := by
  let b := max (5/6-1/48:ℝ) (max (5/6-η) (max (5/6-a/24) (5/6-δ)))
  have hb : 5/6-1/48 ≤ b := le_max_left _ _
  have h₁ : 5/6-η ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 5/6-a/24 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : 5/6-δ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb' : b<5/6 := by
    unfold b
    simp only [max_lt_iff]
    exact ⟨by norm_num,by linarith,by linarith,by linarith⟩
  refine ⟨b,C+M+H*R+(M+W*M),by linarith,hb',by positivity,?_⟩
  intro Z hZ v hv
  have hZ' := zero_lt_one.trans_le hZ
  have hlast : |v| * (M*Z^(-δ)) ≤ W*M*Z^b := by
    refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ M*Z^(-δ))).trans ?_
    rw [show W*Z^(5/6:ℝ)*(M*Z^(-δ)) = W*M*(Z^(5/6:ℝ)*Z^(-δ)) by ring,
      ←Real.rpow_add hZ',←sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ h₃) (by positivity)
  simp only [add_mul]
  rw [mul_right_comm H]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hb) hC)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ h₁) hM))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ h₂) (mul_nonneg hH hR)))
    (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ h₃) hM) hlast)

theorem quarticBodyExceptionMass_one (hC : LocalConductorInput K)
    (hHM : HasseMinkowskiTernaryInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (hCohen : CohenQuarticSpecializationInput)
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hFfin : ∀ q,quarticArchHaarMeasure K (F q)≠⊤)
    (c : ClassGroup (𝓞 K)) (B ρ : ℝ) (hρ : 0≤ρ) (hsmall : ρ≤1/120)
    (q : QuarticAdelicClass K) :
    ∃ D : ℝ, 0≤D ∧ ∀ (Z : ℝ) (hZ : 2≤Z)
      (G : Set (QuarticArchGroup K)), G⊆F q →
      (∀ g, g∈G → quarticArchGrowth g B Z ρ) →
      (∫⁻ g in G, ENNReal.ofReal
        (quarticBodyExceptionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      ENNReal.ofReal (D*Z^(5/6-1/48:ℝ)) := by
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_growth_saving hC hHM hR hI C hf negative hCut
    hCohen F hF hFfin c B ρ hρ hsmall
  refine ⟨D,hD,?_⟩
  intro Z hZ G hG hg
  let U (r : QuarticAdelicClass K) := if r=q then G else ∅
  have hU (r) : U r⊆F r := by
    by_cases hr : r=q
    · simpa [U,hr] using hG
    simp [U,hr]
  have hu (r g) (h : g∈U r) : quarticArchGrowth g B Z ρ := by
    by_cases hr : r=q
    · exact hg g (by simpa [U,hr] using h)
    simp [U,hr] at h
  refine le_trans ?_ (hd Z hZ U hU hu)
  have he : U q = G := by simp [U]
  rw [← he]
  exact ENNReal.le_tsum (f:=fun r : QuarticAdelicClass K =>
    ∫⁻ g in U r, ENNReal.ofReal (quarticBodyExceptionMass (chosenContent c) Z (by linarith) r g)
      ∂quarticArchHaarMeasure K) q

def quarticUnitIntegral (hC : LocalConductorInput K) (A : IntegralContent K)
    (q : QuarticAdelicClass K) (F : Set (QuarticArchGroup K)) (X Z : ℝ) : ℝ :=
  if hZ : 0<Z then ∫ g in F, quarticBodySigned hC X A Z hZ (fun _=>1) q g ∂quarticArchHaarMeasure K
  else 0

theorem quarticUnitIntegral_saving (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    let μ := quarticArchHaarMeasure K
    let A := chosenContent cl
    ∃ F : QuarticAdelicClass K → Set (QuarticArchGroup K),
      (∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) μ) ∧
      ∀ q, UniformShellSaving (fun X Z=>quarticUnitIntegral hC A q (F q) X Z -
        μ.real (F q) * quarticBodyRawPairMain hC X Z) := by
  intro μ A
  let c := quarticConductorPrecision A hC hS hP
  obtain ⟨a,b,ρ,ha,ha',hb,hba,hb',hρ,hρ',hsave,hsmall,hbox⟩ :=
    quarticBodySiegel_exponents K c
  have hSiegel (q : QuarticAdelicClass K) := quarticBodySignedSiegel_discrepancy q A hO hBW
    hA hC hS hP negative hCut C hf a b ρ ha ha' hb hba hb' hρ hρ' hsave
    c (quarticConductorPrecision_ge A hC hS hP) quarticConductorCutGraph
    quarticConductorCutGraph_definable hsmall hbox
  choose F _ hF hFfin hU' using hSiegel
  refine ⟨F,hF,?_⟩
  intro q
  obtain ⟨U,hU,B,M,Z₀,η,_,hM₀,hZ₀,hη,_,hbody⟩ := hU' q
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_one hC hHM hR hI C hf negative hCut hCohen
    F hF hFfin cl B (ρ/2) (by positivity) (by linarith) q
  obtain ⟨W,hW,hw⟩ := rawShellVolume_abs_le hC hS
  have hscale : 0<quarticBodyPairScale K := quarticBodyPairScale_pos
  have hH := quarticBodyHaarError_nonneg A
  obtain ⟨d,E,hd₀,hd₁,hE,he⟩ := shellError_power (μ.real (F q)) D (quarticBodyHaarError A) M
    (quarticBodyPairScale K*W) η a (quarticSiegelSaving K ρ) ENNReal.toReal_nonneg hD hH hM₀
    (mul_nonneg hscale.le hW) hη ha (quarticSiegelSaving_pos hρ)
  refine ⟨d,E,Z₀,hd₀,hd₁,hE,hZ₀,?_⟩
  intro X Z _ hz
  have h2 := hZ₀.trans hz
  have hZ : 0<Z := by linarith
  obtain ⟨hg,ht,hvol,hbdy⟩ := hbody Z hz hZ
  have hmatch := quarticBodyTestMatches_conductor A hC hS hP c le_rfl X Z hZ q
  have hbody' := hbdy (fun _=>1) (quarticConductorParameter A hC c X) (fun _=>by simp)
    X (fun _=>1) (fun g _=>hmatch g)
  have hexc := hd Z h2 (U Z) (hU Z).2 hg
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have hint := (arithmeticOrbitShell_signed hC X Z hZ F hF hHM
    (hfin 2 (by decide) (by decide)) (fun _ _=>1) cl).1 q
  have hmain : |quarticBodyRawPairMain hC X Z| ≤ quarticBodyPairScale K*W*Z^(5/6:ℝ) := by
    rw [quarticBodyRawPairMain,abs_mul,abs_of_pos hscale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw X Z hZ) hscale.le
  dsimp only [quarticUnitIntegral]
  rw [dite_eq_left hZ]
  refine le_trans ?_ (he Z (by linarith) _ hmain)
  refine integratedShellError μ (F q) (U Z) (hU Z).1 (hU Z).2 (hFfin q)
    (quarticBodySigned hC X A Z hZ (fun _=>1) q)
    (quarticBodyCylinderMain A (quarticWeightExceptionalPlaces A) c quarticConductorCutGraph
      (fun _=>1) (quarticConductorParameter A hC c X) (Z^a) Z hZ q)
    _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    hint ?_ (fun g _=>quarticConductorCylinder_raw A hC hS hP c le_rfl hIgusa hM X Z a hZ q g)
      (ht X (fun _=>1) (fun _=>by simp)) hvol
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hbody'.trans (add_le_add hexc le_rfl)

theorem arithmeticOrbitShell_volume_saving (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z=>arithmeticOrbitShell hC (fun _ _=>1) cl X Z -
      quarticBodyCanonicalRatio K * rawShellVolume hC X Z) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  obtain ⟨F,hF,hs⟩ := quarticUnitIntegral_saving
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hCohen hIgusa hM cl
  have hs' := (UniformShellSaving.sum Finset.univ _ hs).mul
    ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := hs'
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hx hz
  have hZ : 0<Z := by linarith
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have ho := (arithmeticOrbitShell_signed hC X Z hZ F hF hHM
    (hfin 2 (by decide) (by decide)) (fun _ _=>1) cl).2
  have hshell := h X Z hx hz
  dsimp only [rawShellVolume]
  rw [ho,←quarticBodyRatio_canonical F hF,←quarticBodyRatio_normalize,←mul_sub,
    tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  simpa only [quarticUnitIntegral,dite_eq_left hZ] using hshell

theorem arithmeticOrbitShell_sample_saving (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z=>arithmeticOrbitShell hC (fun _ _=>1) cl X Z -
      quarticBodyCanonicalRatio K * (((exactRawSample hC (chosenContent cl) X (2*Z)).card:ℝ) -
        (exactRawSample hC (chosenContent cl) X Z).card)) := by
  have hs := arithmeticOrbitShell_volume_saving
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hCohen hIgusa hM cl
  have hp := rawShellVolume_sample_saving hBW.basic hA hC hS hP (chosenContent cl)
  have hh := hs.sub (hp.mul (quarticBodyCanonicalRatio K))
  convert hh using 1
  funext X Z
  ring

/-- Uniform shell saving at level two. Its ratio is independent of the chosen
fundamental domains, the conductor threshold and the content representatives. -/
theorem arithmeticDifference_canonical (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    0<quarticBodyCanonicalRatio K ∧ ∃ b D Z₀ : ℝ, 0<b ∧ b<5/6 ∧ 0≤D ∧ 2≤Z₀ ∧
      ∀ X Z : ℝ, 0<X → Z₀≤Z →
      |arithmeticDifference hC (quarticBodyCanonicalRatio K) (fun _ _=>1) X Z|≤D*Z^b := by
  let : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  refine ⟨quarticBodyCanonicalRatio_pos hO,?_⟩
  have hh := UniformShellSaving.sum Finset.univ _ (arithmeticOrbitShell_sample_saving
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hCohen hIgusa hM)
  simpa [UniformShellSaving,arithmeticDifference] using hh

theorem unitComparison_canonical (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    Centered.UnitComparison hC 2 (quarticBodyCanonicalRatio K) := by
  obtain ⟨_,b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := arithmeticDifference_canonical
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hCohen hIgusa hM
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hx hz
  rw [←difference_eq hC hHM (hfin 2 (by decide) (by decide)),
    ←arithmeticDifference_eq hC hHM (hfin 2 (by decide) (by decide))]
  exact h X Z hx hz

end SelmerRank.QuarticComparison
