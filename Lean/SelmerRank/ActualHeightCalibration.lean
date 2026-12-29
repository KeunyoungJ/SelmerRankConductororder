import SelmerRank.HeightCalibration

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem CountEstimate.eventually_lower {D : ℝ → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hd : 0 < δ) (he : CountEstimate D c δ 1) :
    ∀ᶠ X in atTop, c/2*X^(5/6:ℝ) ≤ D X := by
  have hnz : ∀ᶠ X : ℝ in atTop, c*X^(5/6:ℝ) ≠ 0 := (eventually_gt_atTop (0:ℝ)).mono fun X hX => (mul_pos hc (Real.rpow_pos_of_pos hX _)).ne'
  have ht := (isEquivalent_iff_tendsto_one hnz).mp (denominator_equiv hc hd he)
  filter_upwards [ht.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1)),
    eventually_gt_atTop (0:ℝ)] with X hX hpos
  have hh : 0 < c*X^(5/6:ℝ) := by positivity
  have hX' : (1/2:ℝ) < D X/(c*X^(5/6:ℝ)) := hX
  have := (lt_div_iff₀ hh).mp hX'
  nlinarith

theorem actualHeight_count_lower (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ sieveEta K/16) :
    ∀ᶠ Y in atTop, centralCountConstant hC/2*Y^((5/6)/(1+γ)) ≤
      (heightSample ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y).card := by
  let F := (actualConductorData hC).family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M := by positivity
  have hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E := conductor_le_height hC
  have hc := centralCountConstant_positive hC hS
  have ht := (actualCentralCountEstimate hBW hA hC hS hP negative h hγ hg).eventually_lower hc (by positivity : 0 < γ/24)
  let X (Y : ℝ) := Y^(1/(1+γ))
  have hX : Tendsto X atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [hX.eventually ht,eventually_gt_atTop (0:ℝ)] with Y hY' hY
  have he : X Y^(1+γ) = Y := by
    unfold X
    rw [← Real.rpow_mul hY.le,one_div_mul_cancel (show 1+γ ≠ 0 by linarith),Real.rpow_one]
  have hsub : centralSample F h correctedHeight (X Y) (X Y^(1+γ)) ⊆ heightSample F h M Y := by
    intro E he'
    apply (heightSample_mem F h M hM hNH hY E).mpr
    exact (((Finset.mem_filter.mp he').2).2.trans_eq he).le
  have hle := Finset.card_le_card hsub
  calc
    _ = centralCountConstant hC/2*(X Y)^(5/6:ℝ) := by
      unfold X
      rw [← Real.rpow_mul hY.le]
      congr 2
      ring
    _ ≤ ((centralSample F h correctedHeight (X Y) (X Y^(1+γ))).card:ℝ) := hY'
    _ ≤ _ := by
      change (_:ℝ) ≤ ((heightSample F h M Y).card:ℝ)
      exact_mod_cast hle

/-- A centered shell estimate and the axis error imply a height average limit. -/
theorem actualHeight_limit (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (m : ℕ) (r : ℝ)
    (hs : ShellSaving ((actualConductorData hC).family negative) h
      (testedIncrement ((actualConductorData hC).family negative) m r (fun _ _ => 1)))
    (ha : (fun Y => ∑ E ∈ (heightSample ((actualConductorData hC).family negative) h
      ((496:ℝ)^Module.finrank ℚ K) Y).filter (fun E => regularClass E = false),
        (selmerIncrement ((actualConductorData hC).family negative) m E-r))
      =O[atTop] fun Y : ℝ => Y^(2/3:ℝ))
    : Tendsto (fun Y =>
      heightSum ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y
        (selmerIncrement ((actualConductorData hC).family negative) m) /
      (heightSample ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y).card)
      atTop (𝓝 r) := by
  let F := (actualConductorData hC).family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M := by positivity
  obtain ⟨b,hb,hb',C,hC0,hbound⟩ := height_regular_sum_bound F h M hM hs
  let B : ℝ := max b (2/3)
  have hB : B < 5/6 := max_lt hb' (by norm_num)
  let γ := min (sieveEta K/16) (min (1/8) ((5/6-B)/2))
  have hγ : 0 < γ := lt_min (by positivity [sieveEta_pos (K:=K)]) (lt_min (by norm_num) (by linarith))
  have hg : γ ≤ sieveEta K/16 := min_le_left _ _
  have hγB : γ ≤ (5/6-B)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hγa : B < (5/6)/(1+γ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1+γ)).mpr
    nlinarith [mul_nonneg (show 0 ≤ γ by positivity) (show 0 ≤ 5/6-B by linarith)]
  obtain ⟨A,hA0,hA'⟩ := ha.exists_nonneg
  apply ratio_limit_of_error (a := (5/6)/(1+γ)) (b:=B) (C:=C+A) hγa
    (show 0 < centralCountConstant hC/2 by positivity [centralCountConstant_positive hC hS])
    (actualHeight_count_lower hBW hA hC hS hP negative h hγ hg) _
  filter_upwards [eventually_ge_atTop (1:ℝ),hA'.bound] with Y hY hY'
  let T := heightSample F h M Y
  have he : (T.filter fun E => ¬regularClass E = true) = T.filter (fun E => regularClass E = false) := by
    ext E
    simp [Bool.not_eq_true]
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun E => regularClass E = true)
    (fun E => selmerIncrement F m E-r)
  rw [he] at hsplit
  have hsum : (∑ E ∈ T, (selmerIncrement F m E-r)) = (∑ E ∈ T, selmerIncrement F m E)-r*T.card := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  rw [hsum] at hsplit
  change |(∑ E ∈ T, selmerIncrement F m E)-r*T.card| ≤ (C+A)*Y^B
  rw [← hsplit]
  apply (abs_add_le _ _).trans
  rw [add_mul]
  apply add_le_add
  · exact (hbound Y (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_left _ _)) hC0)
  · rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at hY'
    exact hY'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_right _ _)) hA0)

/-- Calibrate a centered estimate of the increment against the qualitative
height average, with a separate axis error. -/
theorem actualHeight_calibration (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (m : ℕ) (r target : ℝ)
    (hs : ShellSaving ((actualConductorData hC).family negative) h
      (testedIncrement ((actualConductorData hC).family negative) m r (fun _ _ => 1)))
    (ha : (fun Y => ∑ E ∈ (heightSample ((actualConductorData hC).family negative) h
      ((496:ℝ)^Module.finrank ℚ K) Y).filter (fun E => regularClass E = false),
        (selmerIncrement ((actualConductorData hC).family negative) m E-r))
      =O[atTop] fun Y : ℝ => Y^(2/3:ℝ))
    (ht : Tendsto (fun Y =>
      heightSum ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y
        (selmerIncrement ((actualConductorData hC).family negative) m) /
      (heightSample ((actualConductorData hC).family negative) h ((496:ℝ)^Module.finrank ℚ K) Y).card)
      atTop (𝓝 target)) : r = target := by
  exact tendsto_nhds_unique (actualHeight_limit hBW hA hC hS hP negative h m r hs ha) ht

end SelmerRank
