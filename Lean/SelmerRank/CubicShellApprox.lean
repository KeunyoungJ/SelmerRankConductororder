import SelmerRank.CubicNonsectionSaving

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel CubicArchVolume CubicFiniteProduct QuarticComparison ContentShell
variable {K : Type} [Field K] [NumberField K]

theorem cubicNonsectionOrbitSum_bounded (a : IntegralContent K) (hC : LocalConductorInput K)
    (Z₀ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X Z : ℝ, 2 ≤ Z → Z ≤ Z₀ →
      ∀ U : Pair K → ℝ, (∀ p, |U p| ≤ 1) →
        |cubicNonsectionOrbitSum (cubicConductorSample a hC X Z) U| ≤ D := by
  let X₀ := (496:ℝ)^Module.finrank ℚ K * (2*Z₀)
  let T := exactRawSample hC a X₀ (2*Z₀)
  let D := fun (p : Pair K) => |cubicNonsectionOrbitCount p|
  refine ⟨∑ p ∈ T, D p,Finset.sum_nonneg fun p _ => abs_nonneg _,?_⟩
  intro X Z hZ hL U hu
  have hsub : cubicConductorSample a hC X Z ⊆ T := by
    intro p hp
    obtain ⟨ha,hs,_⟩ := (cubicConductorSample_mem a hC X Z p).mp hp
    have ht := (cubicShellTotal_mem hC a Z p).mpr ⟨ha,hs⟩
    have hm := (Finset.mem_sdiff.mp ht).1
    rw [exactRawSample_mem] at hm
    refine (exactRawSample_mem hC a X₀ _ p).mpr
      ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,by linarith [hm.2.2.2.2.1],?_⟩
    exact hm.2.2.2.2.2.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [cubicNonsectionOrbitSum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun p => D p) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => abs_nonneg _)))
  intro p _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu p)

theorem cubicShellApprox_extend {A V : ℝ → ℝ → ℝ} (h : UniformShellSaving (fun X Z => A X Z - V X Z))
    (hsmall : ∀ Z₀ ≥ (2:ℝ), ∃ E : ℝ, 0 ≤ E ∧ ∀ X Z, 0 < X → 2 ≤ Z → Z ≤ Z₀ →
      |A X Z - V X Z| ≤ E) : ShellApprox A V := by
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,hbound⟩ := h
  obtain ⟨E,hE,he⟩ := hsmall Z₀ hZ₀
  refine ⟨b,D+E,hb,hb',by positivity,?_⟩
  intro X Z hx hz
  rcases le_total Z₀ Z with hZ|hZ
  · exact (hbound X Z hx hZ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE)
      (Real.rpow_nonneg (by linarith) _))
  · exact (he X Z hx hz hZ).trans ((le_add_of_nonneg_left hD).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hb.le)))

theorem cubicNonsectionGraph_approx
    {P J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (hO : CubicOrrSiegelCoverInput K)
    (k : ℕ) (hk : 6 ≤ k) (Ω : (P × ArchPair K) × J → Prop) (hΩ : RealExpRegion _ Ω)
    (w : CubicBodyLabels K k → ℝ) (t : ℝ → CubicBodyLabels K k → P)
    (U : ℝ → Pair K → ℝ) (V : ℝ → ℝ → ℝ)
    (hwgt : ∀ l, |w l| ≤ 1) (hu : ∀ X p, |U X p| ≤ 1)
    (hm : ∀ X Z, 0 < X → 0 < Z → ∀ q, cubicShellTestMatches a S k Ω w (t X) q Z
      (cubicConductorSample a hC X Z) (U X))
    (hmain : ∀ X Z d, 0 < X → 0 < Z → 0 < d →
      cubicShellMain a S k Ω w (t X) d Z = pairScale K d * (V X (2*Z) - V X Z)) :
    ShellApprox (fun X Z => cubicNonsectionOrbitSum (cubicConductorSample a hC X Z) (U X))
      (fun X Z => (cubicWeilCovolume K).toReal * (V X (2*Z) - V X Z)) := by
  obtain ⟨F,_⟩ := cubicNormalizedDomains hO
  obtain ⟨B,d,_,hd,ha,hwin⟩ := shell_uniform a
  have hw := hwin d le_rfl
  obtain ⟨b,D,Z₀,hb,hb',hD,hZ₀,he⟩ := cubicNonsectionGraph_bound hBW hA hC hst hP negative h
    hInv hs C hf a S hS F hw hd ha k hk Ω hΩ
  apply cubicShellApprox_extend
  · refine ⟨b,D,Z₀,hb,hb',hD,hZ₀,?_⟩
    intro X Z hx hz
    have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hZ₀.trans hz)
    exact he w (t X) (U X) X Z _ hz hwgt (hu X) (hm X Z hx hz') (hmain X Z d hx hz' hd)
  · intro L hL
    obtain ⟨E,hE,he'⟩ := cubicNonsectionOrbitSum_bounded a hC L
    let J := (3:ℝ)⁻¹ ^ Module.finrank ℚ K * cubicArchScale K d * QuarticPoint.bodyShellBound a 1
    have hp := pairScale_pos hw hd
    have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (by positivity) (cubicArchScale_nonneg _))
      (QuarticPoint.bodyShellBound_pos a 1 zero_lt_one).le
    have hl : 0 < L := by linarith
    refine ⟨E+|(cubicWeilCovolume K).toReal| * (J*L^(5/6:ℝ)/pairScale K d),by positivity,?_⟩
    intro X Z hx hz hZ
    have hz' : 0 < Z := by linarith
    refine (abs_sub _ _).trans (add_le_add (he' X Z hz hZ _ (hu X)) ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [le_div_iff₀ hp, mul_comm, ←abs_of_pos hp,←abs_mul,←hmain X Z d hx hz' hd]
    exact (cubicShellMain_bound a S k Ω w (t X) hInv hs hS hk hwgt d Z hz').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz'.le hZ (by norm_num)) hJ)

end SelmerRank.CubicPoint
