import SelmerRank.ActualHeightCalibration

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem height_axis_error (hC : LocalConductorInput K)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) (r : ℝ) :
    (fun Y => ∑ E ∈ (heightSample ((actualConductorData hC).family negative) h
      ((496:ℝ)^Module.finrank ℚ K) Y).filter (fun E => regularClass E = false),
        (selmerIncrement ((actualConductorData hC).family negative) m E-r))
      =O[atTop] fun Y : ℝ => Y^(2/3:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M+1 := by positivity
  let T (Y : ℝ) := (heightSample F h M Y).filter (fun E => regularClass E = false)
  have hsub (Y : ℝ) : T Y ⊆ axisSample F h ((M+1)*Y) := by
    intro E hE
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1,(Finset.mem_filter.mp hE).2⟩
  obtain ⟨A,hA0,hA⟩ := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).2
      (1/24) (by norm_num)
  have hb := axisSample_isBigO_of_summable F h (by norm_num : 0 < (1/2+1/24:ℝ))
    W.candidateNorm_pos (W.axisMoment_summable negative powerSelmerFiniteness_proved (by norm_num : (1/2:ℝ) < 1/2+1/24))
  have hw (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
      (fun Y => ∑ E ∈ T Y, selmerSize F j E) =O[atTop] fun Y : ℝ => Y^(2/3:ℝ) := by
    have ha := (weighted_axes_isBigO F h (by norm_num : 0 ≤ (1/24:ℝ)) hA0 j (hA j hj hj') hb).comp_tendsto
      (tendsto_id.const_mul_atTop hM)
    have hh : (fun Y : ℝ => ((M+1)*Y)^(1/2+2*(1/24):ℝ)) =O[atTop] fun Y : ℝ => Y^(2/3:ℝ) := by
      have hq := (power_isBigO (by norm_num : (1/2+2*(1/24):ℝ) ≤ 2/3)).const_mul_left ((M+1)^(1/2+2*(1/24):ℝ))
      refine hq.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (0:ℝ)] with Y hY
      exact (Real.mul_rpow hM.le hY).symm
    apply (IsBigO.of_norm_le (g := fun Y => ∑ E ∈ axisSample F h ((M+1)*Y), selmerSize F j E) ?_).trans (ha.trans hh)
    intro Y
    rw [Real.norm_of_nonneg (show 0 ≤ ∑ E ∈ T Y, selmerSize F j E by positivity)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub Y) (fun _ _ _ => by positivity)
  let k : ℕ := if m=4 then 2 else 1
  have hk : 1 ≤ k ∧ k ≤ 5 := by unfold k; split <;> decide
  have h₁ := selmerPointFamily_one W.candidateNorm negative
  apply (IsBigO.of_norm_le ?_).trans (((hw m (by omega) hm').add (hw k hk.1 hk.2)).add
    ((hw 1 le_rfl (by decide)).const_mul_left |r|))
  intro Y
  simp only [Real.norm_eq_abs]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro E _
  have he : (if m=4 then selmerSize F 2 E else 1) = selmerSize F k E := by
    unfold k
    split <;> simp [F,WildExponents.family,h₁]
  rw [selmerIncrement,he,show selmerSize F 1 E = 1 from h₁ E,mul_one]
  have hm0 : 0 ≤ selmerSize F m E := by positivity
  have hk0 : 0 ≤ selmerSize F k E := by positivity
  change |selmerSize F m E-selmerSize F k E-r| ≤ selmerSize F m E+selmerSize F k E+|r|
  have hs : |selmerSize F m E-selmerSize F k E| ≤ selmerSize F m E+selmerSize F k E := by
    simpa only [abs_of_nonneg hm0,abs_of_nonneg hk0] using (abs_sub (selmerSize F m E) (selmerSize F k E))
  exact (abs_sub (selmerSize F m E-selmerSize F k E) r).trans (add_le_add hs le_rfl)

theorem actualHeight_calibration_of_shell (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) (r : ℝ)
    (hs : ShellSaving ((actualConductorData hC).family negative) h
      (testedIncrement ((actualConductorData hC).family negative) m r (fun _ _ => 1)))
    (ht : Tendsto (fun Y =>
      heightSum ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y
        (selmerIncrement ((actualConductorData hC).family negative) m) /
      (heightSample ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y).card)
      atTop (𝓝 (m:ℝ))) : r = m :=
  actualHeight_calibration hBW hA hC hS hP negative h m r m hs
    (height_axis_error hC hR hI hG C hf negative h hm hm' r) ht

end SelmerRank
