import SelmerRank.HigherDirectUnit
import SelmerRank.HigherBrauerBody

/-! Level two with splitting obtained by scalar Brauer restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodyExceptionMass_integral_saving_brauer (hC : LocalConductorInput K)
    (hHM : HigherRecord.BrauerRestrictionInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hFfin : ∀ q, quarticArchHaarMeasure K (F q)≠⊤)
    (R ρ : ℝ) (hR' : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ D : ℝ, 0≤D ∧ ∀ (c : ClassGroup (𝓞 K)) (Z : ℝ) (hZ : 2≤Z)
      (G : QuarticAdelicClass K→Set (QuarticArchGroup K)), (∀ q,G q⊆F q) →
      (∀ q g, g∈G q → ∀ (hz : 0<Z), ∀ x∈quarticBodyPoints (chosenContent c) Z hz q g,
        ∀ i, ‖quarticMixedCoeffs x.val i‖≤R*Z^(quarticBoxExponent K ρ)) →
      (∑' q : QuarticAdelicClass K, ∫⁻ g in G q, ENNReal.ofReal
        (quarticBodyExceptionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      ENNReal.ofReal (D*Z^(5/6-1/48:ℝ)) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  let H := quarticArchHaarMeasure K
  let W := H (quarticArchSmallWindow K)
  let e : ℝ := 5/6-1/48
  have hW := (quarticArchSmallWindow_haar (K:=K)).2
  choose M hM hr using fun q : QuarticAdelicClass K=>quarticBodyRootMass_saving_direct q R ρ hR' hρ hsmall
  obtain ⟨D,hD,ht⟩ := quarticBodyTorsionMass_integral_saving_brauer hC hHM hR hI C hf negative hCut
  refine ⟨(∑ q : QuarticAdelicClass K, M q*(H (F q)).toReal)+W.toReal*D,
    add_nonneg (Finset.sum_nonneg (fun q _=>mul_nonneg (hM q) ENNReal.toReal_nonneg))
      (mul_nonneg ENNReal.toReal_nonneg hD),?_⟩
  intro c Z hZ G hG hbox
  let a := chosenContent c
  let hz : 0<Z := zero_lt_one.trans_le (le_trans (by norm_num : (1:ℝ)≤2) hZ)
  have hz₁ : 1≤Z := le_trans (by norm_num) hZ
  let root (q : QuarticAdelicClass K) (g : QuarticArchGroup K) := ENNReal.ofReal (quarticBodyRootMass a Z hz q g)
  let tor (q : QuarticAdelicClass K) (g : QuarticArchGroup K) := ENNReal.ofReal (quarticBodyTorsionMass a Z hz q g)
  have hfinite := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have htor (q : QuarticAdelicClass K) : Measurable (tor q) := by
    unfold tor
    simp_rw [quarticBodyTorsionMass_tally hC]
    apply quarticBodyTally_measurable
    · intro p _
      let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) :=
        hfinite 2 (by decide) (by decide) (pairClass p)
      exact (orbitCount_eq_brauer p hHM).1
    · exact fun p hp=>((quarticTorsionBodySample_mem hC a Z p).1 hp).2.1
  have hsplit (q : QuarticAdelicClass K) :
      (∫⁻ g in G q, ENNReal.ofReal (quarticBodyExceptionMass a Z hz q g) ∂H) ≤
        (∫⁻ g in G q,root q g ∂H)+(∫⁻ g in G q,tor q g ∂H) := by
    rw [←lintegral_add_right (root q) (htor q)]
    apply lintegral_mono
    intro g
    change ENNReal.ofReal (quarticBodyExceptionMass a Z hz q g)≤root q g+tor q g
    rw [quarticBodyExceptionMass_decompose]
    exact ENNReal.ofReal_add_le
  have hr' (q : QuarticAdelicClass K) :
      (∫⁻ g in G q,root q g ∂H)≤ENNReal.ofReal (M q*Z^e)*H (F q) := by
    have h := setLIntegral_mono (μ:=H) (s:=G q) (measurable_const (a:=ENNReal.ofReal (M q*Z^e)))
      (fun g hg=>ENNReal.ofReal_le_ofReal (hr q a Z hz₁ g (hbox q g hg hz)))
    rw [setLIntegral_const] at h
    exact h.trans (mul_le_mul' le_rfl (measure_mono (hG q)))
  have ht' (q : QuarticAdelicClass K) :
      (∫⁻ g in G q,tor q g ∂H)≤∫⁻ g in F q,tor q g ∂H := lintegral_mono_set (hG q)
  have hpow : Z^(7/12:ℝ)≤Z^e :=
    Real.rpow_le_rpow_of_exponent_le hz₁ (show (7/12:ℝ)≤e by dsimp [e]; norm_num)
  change (∑' q : QuarticAdelicClass K,∫⁻ g in G q,ENNReal.ofReal
    (quarticBodyExceptionMass a Z hz q g) ∂H)≤_
  calc
    _ ≤ ∑' q : QuarticAdelicClass K,((∫⁻ g in G q,root q g ∂H)+(∫⁻ g in G q,tor q g ∂H)) :=
      ENNReal.tsum_le_tsum hsplit
    _ ≤ (∑' q : QuarticAdelicClass K,ENNReal.ofReal (M q*Z^e)*H (F q))+
        (W*ENNReal.ofReal (D*Z^e)) := by
      rw [ENNReal.tsum_add]
      apply add_le_add (ENNReal.tsum_le_tsum hr')
      exact ((ENNReal.tsum_le_tsum ht').trans (ht c Z hZ F hF)).trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hD)))
    _ = _ := by
      have hq (q : QuarticAdelicClass K) : ENNReal.ofReal (M q*Z^e)*H (F q)=
          ENNReal.ofReal ((M q*(H (F q)).toReal)*Z^e) := by
        rw [mul_right_comm (M q),ENNReal.ofReal_mul (mul_nonneg (hM q) (by positivity)),
          ENNReal.ofReal_toReal (hFfin q)]
      have hw : W*ENNReal.ofReal (D*Z^e)=ENNReal.ofReal ((W.toReal*D)*Z^e) := by
        rw [mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hW]
      rw [tsum_fintype,hw]
      simp_rw [hq]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun q _=>by
          exact mul_nonneg (mul_nonneg (hM q) ENNReal.toReal_nonneg) (by positivity)),
        ←ENNReal.ofReal_add (Finset.sum_nonneg (fun q _=>
          mul_nonneg (mul_nonneg (hM q) ENNReal.toReal_nonneg) (by positivity)))
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hD) (by positivity)),
        add_mul,Finset.sum_mul]

theorem quarticBodyExceptionMass_growth_saving_brauer (hC : LocalConductorInput K)
    (hHM : HigherRecord.BrauerRestrictionInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hFfin : ∀ q,quarticArchHaarMeasure K (F q)≠⊤)
    (c : ClassGroup (𝓞 K)) (B ρ : ℝ) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ D : ℝ, 0≤D ∧ ∀ (Z : ℝ) (hZ : 2≤Z)
      (G : QuarticAdelicClass K→Set (QuarticArchGroup K)), (∀ q,G q⊆F q) →
      (∀ q g, g∈G q → quarticArchGrowth g B Z ρ) →
      (∑' q : QuarticAdelicClass K,∫⁻ g in G q, ENNReal.ofReal
        (quarticBodyExceptionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      ENNReal.ofReal (D*Z^(5/6-1/48:ℝ)) := by
  let a := chosenContent c
  obtain ⟨R,_,hr⟩ := quarticShellWindow_box (P:=ℝ) (D:=ℝ) a B
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_integral_saving_brauer hC hHM hR hI C hf negative hCut
    F hF hFfin (max 2 R) ρ (le_max_left _ _) hρ hsmall
  refine ⟨D,hD,?_⟩
  intro Z hZ G hG hg
  apply hd c Z hZ G hG
  intro q g hmem hz x hx i
  obtain ⟨σ,b,h⟩ := (quarticBodyPoints_mem ..).1 hx
  have he := hr (fun _=>True) σ b Z hz g ρ (hg q g hmem) 0 (quarticMixedCoeffs x.val) h i
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.le _))

end SelmerRank.QuarticPoint

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.QuarticComparison
open HomogeneousDiscriminant QuarticDescent QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodyExceptionMass_one_brauer (hC : LocalConductorInput K)
    (hHM : HigherRecord.BrauerRestrictionInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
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
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_growth_saving_brauer hC hHM hR hI C hf negative hCut
    F hF hFfin c B ρ hρ hsmall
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

theorem quarticUnitIntegral_saving_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K)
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
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_one_brauer hC hHM hR hI C hf negative hCut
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
  have hint := (arithmeticOrbitShell_signed_brauer hC X Z hZ F hF hHM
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
    hint ?_ (fun g _=>quarticConductorCylinder_raw A hC hS hP c le_rfl CubicLocalChange.igusa hM X Z a hZ q g)
      (ht X (fun _=>1) (fun _=>by simp)) hvol
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hbody'.trans (add_le_add hexc le_rfl)

theorem arithmeticOrbitShell_volume_saving_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z=>arithmeticOrbitShell hC (fun _ _=>1) cl X Z -
      quarticBodyCanonicalRatio K * rawShellVolume hC X Z) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  obtain ⟨F,hF,hs⟩ := quarticUnitIntegral_saving_brauer
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hM cl
  have hs' := (UniformShellSaving.sum Finset.univ _ hs).mul
    ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := hs'
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hx hz
  have hZ : 0<Z := by linarith
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have ho := (arithmeticOrbitShell_signed_brauer hC X Z hZ F hF hHM
    (hfin 2 (by decide) (by decide)) (fun _ _=>1) cl).2
  have hshell := h X Z hx hz
  dsimp only [rawShellVolume]
  rw [ho,←quarticBodyRatio_canonical F hF,←quarticBodyRatio_normalize,←mul_sub,
    tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  simpa only [quarticUnitIntegral,dite_eq_left hZ] using hshell

theorem arithmeticOrbitShell_sample_saving_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    UniformShellSaving (fun X Z=>arithmeticOrbitShell hC (fun _ _=>1) cl X Z -
      quarticBodyCanonicalRatio K * (((exactRawSample hC (chosenContent cl) X (2*Z)).card:ℝ) -
        (exactRawSample hC (chosenContent cl) X Z).card)) := by
  have hs := arithmeticOrbitShell_volume_saving_brauer
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hM cl
  have hp := rawShellVolume_sample_saving hBW.basic hA hC hS hP (chosenContent cl)
  have hh := hs.sub (hp.mul (quarticBodyCanonicalRatio K))
  convert hh using 1
  funext X Z
  ring

/-- Uniform shell saving at level two. Its ratio is independent of the chosen
fundamental domains, the conductor threshold and the content representatives. -/
theorem arithmeticDifference_canonical_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K) :
    0<quarticBodyCanonicalRatio K ∧ ∃ b D Z₀ : ℝ, 0<b ∧ b<5/6 ∧ 0≤D ∧ 2≤Z₀ ∧
      ∀ X Z : ℝ, 0<X → Z₀≤Z →
      |arithmeticDifference hC (quarticBodyCanonicalRatio K) (fun _ _=>1) X Z|≤D*Z^b := by
  let : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  refine ⟨quarticBodyCanonicalRatio_pos hO,?_⟩
  have hh := UniformShellSaving.sum Finset.univ _ (arithmeticOrbitShell_sample_saving_brauer
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hM)
  simpa [UniformShellSaving,arithmeticDifference] using hh

theorem unitComparison_canonical_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K) :
    Centered.UnitComparison hC 2 (quarticBodyCanonicalRatio K) := by
  obtain ⟨_,b,D,Z₀,hb,hb',hD,hZ₀,h⟩ := arithmeticDifference_canonical_brauer
    hO hBW hA hC hS hP negative hCut C hf hHM hR hI hM
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro X Z hx hz
  rw [←difference_eq_brauer hC hHM (hfin 2 (by decide) (by decide)),
    ←arithmeticDifference_eq_brauer hC hHM (hfin 2 (by decide) (by decide))]
  exact h X Z hx hz

end SelmerRank.QuarticComparison

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.QuarticComparison
open QuarticPoint

variable {K : Type} [Field K] [NumberField K]

theorem unitComparison_two_brauer (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (negative : IsoClass K → Bool)
    (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hHM : HigherRecord.BrauerRestrictionInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hM : MattuckInput K) (hW : WeilPGL2Input K) : Centered.UnitComparison hC 2 2 := by
  rw [← quarticBodyCanonicalRatio_tamagawa hW]
  exact unitComparison_canonical_brauer hO hBW hA hC hS hP negative hCut C hf hHM hR hI hM

end SelmerRank.QuarticComparison

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open QuarticPoint QuarticComparison CubicPoint

variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hW : WeilPGL2Input K) (hA : ClosedPointSupportBound K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hM : MattuckInput K) (negative : IsoClass K → Bool)

local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hW hA hSt hP hred hI hf hBW hM in
theorem unit_increment_two_brauer (hO : QuarticOrrSiegelCoverInput K) (hHM : HigherRecord.BrauerRestrictionInput K) :
    IncrementComparison F₀ h₀ 2 (fun _ _ => 1) := by
  apply signed_increment hC hred hI C hf negative _ 2 _ (by decide) (by decide)
    (fun _ _ => by norm_num)
  norm_num
  exact unitComparison_two_brauer hO hBW (fixedExtension_of_supportBound hA) hC hSt hP negative
    h₀ C hf hHM hred hI hM hW

end SelmerRank.HigherRecord
