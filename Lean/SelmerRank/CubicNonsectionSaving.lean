import SelmerRank.CubicSectionBox
import SelmerRank.CubicNonsectionIntegral
import SelmerRank.CubicNonsectionAverage
import SelmerRank.CubicWeilDomain
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison
variable {K : Type} [Field K] [NumberField K]


theorem cubicNonsectionGraph_bound
    {P J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    {B d : ℝ} (hw : GoodWindow K B d) (hd : 0 < d) (ha : ShellBound a B)
    (k : ℕ) (hk : 6 ≤ k) (Ω : (P × ArchPair K) × J → Prop) (hΩ : RealExpRegion _ Ω) :
    ∃ b D Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ D ∧ 2 ≤ Z₀ ∧
      ∀ (w : CubicBodyLabels K k → ℝ) (t : CubicBodyLabels K k → P)
        (U : Pair K → ℝ) (X Z V : ℝ), Z₀ ≤ Z →
      (∀ l, |w l| ≤ 1) → (∀ p, |U p| ≤ 1) →
      (∀ q, cubicShellTestMatches a S k Ω w t q Z (cubicConductorSample a hC X Z) U) →
      cubicShellMain a S k Ω w t d Z = pairScale K d * V →
      |cubicNonsectionOrbitSum (cubicConductorSample a hC X Z) U -
        (cubicWeilCovolume K).toReal * V| ≤ D * Z^b := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  obtain ⟨δ,r,hδ,hδ',hsmall,hr,hr',hbox'⟩ := cubicShellSaving_exponents K k
  let n := (Module.finrank ℚ K:ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  let ρ := min r (1/(1920*n))
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρ' : 20*ρ < δ/512/96 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hr'
  have hbox : 10*ρ ≤ cubicLatticeSaving K :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hbox'
  have hsec : 10*ρ ≤ 1/(192*n) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 10)).trans_eq ?_
    ring
  choose N Z₂ hN hZ₂ hs' using fun q => cubicSectionBody_bound a q hInv (F q) hw ha ρ hρ.le hsec
  choose M Z₁ hM' hZ₁ hbound using fun q => cubicNonsectionIntegral_saving a S k
    Ω q hBW hA hC hst hP negative h hInv hs C hf hS hk
    hΩ (F q) hw hd ha δ ρ hδ hδ' hsmall hρ hρ' hbox
  let η := min (min (δ/512/192) (ρ/(6*n))) (1/(192*n))
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη' : η < 5/6 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let W := (cubicArchHaarMeasure K).real (cubicSmallWindow K d)
  have hW : 0 ≤ W := measureReal_nonneg
  have hsum : 0 ≤ ∑ q, (N q + M q) := Finset.sum_nonneg (fun q _ => add_nonneg (hN q) (hM' q))
  let Z₀ := max 2 (Finset.univ.sup' Finset.univ_nonempty (fun q => max (Z₁ q) (Z₂ q)))
  refine ⟨5/6-η,W⁻¹*∑ q,(N q + M q),Z₀,by linarith,by linarith,by positivity,le_max_left _ _,?_⟩
  intro w t U X Z V hZ hwgt hu hm hmain
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((le_max_left _ _).trans hZ)
  have hq (q) : max (Z₁ q) (Z₂ q) ≤ Z :=
    (Finset.le_sup' (fun q => max (Z₁ q) (Z₂ q)) (Finset.mem_univ q)).trans ((le_max_right _ _).trans hZ)
  let T := cubicConductorSample a hC X Z
  have ht (p) (hp : p ∈ T) := (cubicConductorSample_mem a hC X Z p).mp hp
  obtain ⟨_,_,hcount⟩ := cubicSolubleOrbit_count hInv C hf a 1 zero_lt_one
  obtain ⟨hi,he⟩ := cubicNonsectionAverage_signed a Z d hInv hs hz hd hw.det F T U
    (fun p hp => (hcount Z hz p (ht p hp).1 (ht p hp).2.1).1)
    (fun p hp => ⟨(ht p hp).1,(ht p hp).2.1⟩)
  rw [he,←cubicDomainScale_covolume d hd hw.det F,mul_assoc,←hmain,cubicDomainScale,mul_assoc,
    ←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hW),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hW)
  rw [tsum_fintype,tsum_fintype,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  obtain ⟨hfin,hsec'⟩ := hs' q Z ((le_max_right _ _).trans (hq q))
  have hb := hbound q Z ((le_max_left _ _).trans (hq q)) w t T U hwgt hu (hm q) (hi q) hfin
  have hz' : 1 ≤ Z := by linarith [(le_max_left (2:ℝ) (Finset.univ.sup' Finset.univ_nonempty
    (fun q => max (Z₁ q) (Z₂ q)))).trans hZ]
  refine hb.trans ?_
  rw [add_mul]
  exact add_le_add (hsec'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hz' (sub_le_sub_left (min_le_right _ _) _)) (hN q)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz'
      (sub_le_sub_left (min_le_left _ _) _)) (hM' q))

theorem cubicNonsectionOrbitShell_bound
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hM : MattuckInput K)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    {B d : ℝ} (hw : GoodWindow K B d) (hd : 0 < d) (ha : ShellBound a B) :
    ∃ b D Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ D ∧ 2 ≤ Z₀ ∧
      ∀ (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ), (∀ r, |u r| ≤ 1) →
      ∀ X Z : ℝ, Z₀ ≤ Z →
      |cubicNonsectionOrbitSum (cubicConductorSample a hC X Z)
        (fun p => u (localRecord hC S (classFiniteData (pairClass p)))) -
        (cubicWeilCovolume K).toReal *
          (signedPairVolume hC S u X (2*Z) - signedPairVolume hC S u X Z)| ≤
        D * Z^b := by
  let k := cubicConductorPrecision hC hst hP
  have hk : 6 ≤ k := cubicConductorPrecision_ge hC hst hP
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,he⟩ := cubicNonsectionGraph_bound hBW hA hC hst hP negative h
    hInv hs C hf a S hS F hw hd ha k hk quarticConductorCutGraph quarticConductorCutGraph_definable
  refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
  intro u hu X Z hZ
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hZ₀.trans hZ)
  exact he (fun l => u (cubicConductorRecord a hC k l)) (cubicConductorParameter a hC k X) _
    X Z _ hZ (fun _ => hu _) (fun _ => hu _)
    (fun q => cubicShellTestMatches_conductor_weighted a hC hst hP k le_rfl X Z S hS hInv hs q u)
    (shell_signed hInv hs a hC hst hP k le_rfl S hS u hu hM X Z d hz)

end SelmerRank.CubicPoint
