import SelmerRank.CubicShellAggregate
import SelmerRank.CubicFiniteProduct

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison
variable {K : Type} [Field K] [NumberField K]

def cubicConductorOrbitShell (a : IntegralContent K) (hC : LocalConductorInput K)
    (S : Finset (FinitePrime K)) (u : (FinitePrime K → Option (ℕ × ℕ)) → ℝ) (X Z : ℝ) : ℝ :=
  cubicShellOrbitSum (cubicConductorSample a hC X Z)
    (fun p => u (localRecord hC S (classFiniteData (pairClass p))))

theorem cubicConductorOrbitShell_bound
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
      |cubicConductorOrbitShell a hC S u X Z -
        cubicDomainScale d F * pairScale K d *
          (signedPairVolume hC S u X (2*Z) - signedPairVolume hC S u X Z)| ≤
        2 * ((cubicShellTotal hC a Z).card:ℝ) + D * Z^b := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  let k := cubicConductorPrecision hC hst hP
  have hk : 6 ≤ k := cubicConductorPrecision_ge hC hst hP
  obtain ⟨δ,ρ,hδ,hδ',hsmall,hρ,hρ',hbox⟩ := cubicShellSaving_exponents K k
  choose M Z₁ hM' hZ₁ hbound using fun q => cubicShellIntegral_saving a S k
    quarticConductorCutGraph q hBW hA hC hst hP negative h hInv hs C hf hS hk
    quarticConductorCutGraph_definable (F q) hw hd ha δ ρ hδ hδ' hsmall hρ hρ' hbox
  let η := min (δ/512/192) (ρ/(6*(Module.finrank ℚ K:ℝ)))
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη' : η < 5/6 := (min_le_left _ _).trans_lt (by linarith)
  let W := (cubicArchHaarMeasure K).real (cubicSmallWindow K d)
  have hW : 0 ≤ W := measureReal_nonneg
  have hsum : 0 ≤ ∑ q, M q := Finset.sum_nonneg (fun q _ => hM' q)
  let Z₀ := max 2 (Finset.univ.sup' Finset.univ_nonempty Z₁)
  refine ⟨5/6-η,W⁻¹*∑ q,M q,Z₀,by linarith,by linarith,by positivity,le_max_left _ _,?_⟩
  intro u hu X Z hZ
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((le_max_left _ _).trans hZ)
  have hq (q) : Z₁ q ≤ Z :=
    (Finset.le_sup' Z₁ (Finset.mem_univ q)).trans ((le_max_right _ _).trans hZ)
  let T := cubicConductorSample a hC X Z
  let U := fun p => u (localRecord hC S (classFiniteData (pairClass p)))
  let t := cubicConductorParameter a hC k X
  let w := fun l => u (cubicConductorRecord a hC k l)
  let V := cubicShellMain a S k quarticConductorCutGraph w t d Z
  have ht (p) (hp : p ∈ T) := (cubicConductorSample_mem a hC X Z p).mp hp
  have ht₀ (p) (hp : p ∈ cubicShellTotal hC a Z) := (cubicShellTotal_mem hC a Z p).mp hp
  obtain ⟨_,_,hcount⟩ := cubicSolubleOrbit_count hInv C hf a 1 zero_lt_one
  have he := cubicShellCombine a Z d hInv hs hz hd hw.det F T (cubicShellTotal hC a Z) U
    (fun p hp => (hcount Z hz p (ht p hp).1 (ht p hp).2.1).1)
    (fun p hp => ⟨(ht p hp).1,(ht p hp).2.1⟩)
    (fun p hp => (hcount Z hz p (ht₀ p hp).1 (ht₀ p hp).2).1)
    ht₀ (fun p hp hp' => (cubicShellTotal_mem hC a Z p).mpr ⟨hp,hp'⟩)
    V (fun q => M q * Z^(5/6-η))
    (fun q => hbound q Z (hq q) w t T U (fun _ => hu _) (fun _ => hu _)
      (cubicShellTestMatches_conductor_weighted a hC hst hP k le_rfl X Z S hS hInv hs q u))
  have hmain : V = pairScale K d * (signedPairVolume hC S u X (2*Z) - signedPairVolume hC S u X Z) :=
    shell_signed hInv hs a hC hst hP k le_rfl S hS u hu hM X Z d hz
  rw [cubicConductorOrbitShell,mul_assoc,←hmain]
  refine he.trans_eq ?_
  rw [tsum_fintype,←Finset.sum_mul,←mul_assoc]

end SelmerRank.CubicPoint
