import SelmerRank.HeightShell

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Classical Topology NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)
    (M : ℝ) (hM : 0 < M) (hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E)

def heightSample (Y : ℝ) : Finset (IsoClass K) :=
  (sample F h ((M+1)*Y)).filter (fun E => correctedHeight E ≤ Y)

include hM hNH in
theorem heightSample_mem {Y : ℝ} (hY : 0 < Y) (E : IsoClass K) :
    E ∈ heightSample F h M Y ↔ correctedHeight E ≤ Y := by
  unfold heightSample sample
  rw [Finset.mem_filter,Set.Finite.mem_toFinset]
  change ((F.norm E:ℝ) < (M+1)*Y ∧ correctedHeight E ≤ Y) ↔ _
  exact ⟨And.right,fun he => ⟨by nlinarith [hNH E],he⟩⟩

def heightSum (Y : ℝ) (w : IsoClass K → ℝ) : ℝ :=
  ∑ E ∈ heightSample F h M Y, w E

include hM in
theorem height_regular_sum_bound {m : ℕ} {r : ℝ}
    (hs : ShellSaving F h (testedIncrement F m r (fun _ _ => 1))) :
    ∃ b : ℝ, 0 < b ∧ b < 5/6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y →
      |∑ E ∈ (heightSample F h M Y).filter (fun E => regularClass E = true),
          (selmerIncrement F m E-r)| ≤ C*Y^b := by
  obtain ⟨b,hb,hb',C,hC,hh⟩ := hs.cumulative F h
  refine ⟨b,hb,hb',C*2^b,by positivity,fun Y hY => ?_⟩
  let X := (M+1)*Y
  let T := (sample F h X).filter (fun E => Y < correctedHeight E)
  let Z := min (2*Y) (if ht : T.Nonempty then T.inf' ht correctedHeight else 2*Y)
  have hYZ : Y < Z := by
    dsimp [Z]
    apply lt_min (by linarith)
    split_ifs with ht
    · rw [Finset.lt_inf'_iff]
      intro E he
      exact (Finset.mem_filter.mp he).2
    · linarith
  have hZ : Z ≤ 2*Y := min_le_left _ _
  have hpos : 0 < Z := hY.trans hYZ
  have hEq : (heightSample F h M Y).filter (fun E => regularClass E = true) =
      centralSample F h correctedHeight X Z := by
    ext E
    simp only [heightSample,centralSample,Finset.mem_filter,X]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨ha,hc,hb.trans_lt hYZ⟩
    · rintro ⟨ha,hb,hc⟩
      refine ⟨⟨ha,?_⟩,hb⟩
      by_contra! hn
      have he : E ∈ T := Finset.mem_filter.mpr ⟨ha,hn⟩
      have ht : T.Nonempty := ⟨E,he⟩
      have hh' : Z ≤ correctedHeight E := by
        dsimp [Z]
        rw [dite_eq_left ht]
        exact (min_le_right _ _).trans (Finset.inf'_le _ he)
      exact (not_lt.mpr hh') hc
  rw [hEq]
  calc
    _ = |regularTestSum F h (testedIncrement F m r (fun _ _ => 1)) X Z| := by
      simp [regularTestSum,testedIncrement]
    _ ≤ C*Z^b := hh X Z (by dsimp [X]; positivity) hpos
    _ ≤ C*2^b*Y^b := by
      rw [mul_assoc,← Real.mul_rpow (by norm_num) hY.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hZ hb.le) hC

/-- A power-saving centered estimate and a lower growth bound imply the ratio limit. -/
theorem ratio_limit_of_error {A D : ℝ → ℝ} {r b a C c : ℝ}
    (ha : b < a) (hc : 0 < c)
    (hd : ∀ᶠ Y in atTop, c*Y^a ≤ D Y)
    (he : ∀ᶠ Y in atTop, |A Y-r*D Y| ≤ C*Y^b)
    : Tendsto (fun Y => A Y / D Y) atTop (𝓝 r) := by
  have hp : ∀ᶠ Y in atTop, 0 < D Y := by
    filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with Y hD hY
    exact (mul_pos hc (Real.rpow_pos_of_pos hY _)).trans_le hD
  have hzero : Tendsto (fun Y => A Y / D Y-r) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun Y : ℝ => (C/c)*Y^(b-a))
    · filter_upwards [hd,he,hp,eventually_gt_atTop (0:ℝ)] with Y hD hE hpos hY
      rw [Real.norm_eq_abs,div_sub' hpos.ne',abs_div,abs_of_pos hpos,mul_comm (D Y) r]
      calc
        _ ≤ C*Y^b / D Y := div_le_div_of_nonneg_right hE hpos.le
        _ ≤ C*Y^b / (c*Y^a) := div_le_div_of_nonneg_left ((abs_nonneg _).trans hE) (by positivity) hD
        _ = _ := by rw [Real.rpow_sub hY]; ring
    · simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul (C/c)
  exact tendsto_sub_nhds_zero_iff.mp hzero

/-- Qualitative calibration needs only a lower growth bound of the
height denominator and a power-saving estimate of the centered sum. -/
theorem calibrate_ratio {A D : ℝ → ℝ} {r target b a C c : ℝ}
    (ha : b < a) (hc : 0 < c)
    (hd : ∀ᶠ Y in atTop, c*Y^a ≤ D Y)
    (he : ∀ᶠ Y in atTop, |A Y-r*D Y| ≤ C*Y^b)
    (ht : Tendsto (fun Y => A Y / D Y) atTop (𝓝 target)) : r = target := by
  exact tendsto_nhds_unique (ratio_limit_of_error ha hc hd he) ht

end SelmerRank
