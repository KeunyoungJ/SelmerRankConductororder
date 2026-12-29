import SelmerRank.ArchRadialMeasure

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open NumberField.Units.dirichletUnitTheorem Module
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archPairHeight_log (p : ArchPair K) (hp : archRegular p) :
    Real.log (archPairHeight p) = ∑ v : InfinitePlace K, (v.mult:ℝ)*Real.log (placeHeight p v) := by
  unfold archPairHeight
  rw [Real.log_prod (fun v _ => pow_ne_zero _ (placeHeight_pos p hp v).ne')]
  simp_rw [Real.log_pow]

def archCenteredLog (p : ArchPair K) (v : InfinitePlace K) : ℝ :=
  (v.mult:ℝ)*(Real.log (placeHeight p v)-Real.log (archPairHeight p)/(Module.finrank ℚ K:ℝ))/12

theorem archCenteredLog_sum (p : ArchPair K) (hp : archRegular p) :
    ∑ v : InfinitePlace K, archCenteredLog p v = 0 := by
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  simp only [archCenteredLog,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Nat.cast_sum,sum_mult_eq,← archPairHeight_log p hp]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem archRegionLog_bound : ∃ R : ℝ, 0 ≤ R ∧
    ∀ p : ArchPair K, archDomain p → ∀ v : InfinitePlace K, |archCenteredLog p v| ≤ R := by
  let B : ℝ := ∑ i, ‖unitRegionBasis K i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  let R := (Fintype.card (InfinitePlace K):ℝ)*B
  have hR : 0 ≤ R := by positivity
  refine ⟨R,hR,?_⟩
  intro p hp v
  have hfr := (ZSpan.fract_eq_self (b := unitRegionBasis K)).mpr hp.2
  have hn : ‖archCenter p‖ ≤ B := by
    rw [← hfr]
    exact ZSpan.norm_fract_le _ _
  have hother (w : InfinitePlace K) (hw : w ≠ w₀) :
      |archCenteredLog p w| ≤ B := by
    calc
      _ = ‖archCenter p ⟨w,hw⟩‖ := Real.norm_eq_abs _ |>.symm
      _ ≤ _ := (norm_le_pi_norm (archCenter p) ⟨w,hw⟩).trans hn
  by_cases hv : v = w₀
  · subst v
    have hh := Finset.sum_erase_add (Finset.univ : Finset (InfinitePlace K))
      (archCenteredLog p) (Finset.mem_univ w₀)
    rw [archCenteredLog_sum p hp.1] at hh
    have he : archCenteredLog p w₀ = -(∑ w ∈ Finset.univ.erase w₀, archCenteredLog p w) := by linarith
    rw [he,abs_neg]
    calc
      _ ≤ ∑ w ∈ Finset.univ.erase w₀, |archCenteredLog p w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ Finset.univ.erase w₀, B := Finset.sum_le_sum fun w hw =>
        hother w (Finset.ne_of_mem_erase hw)
      _ ≤ R := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hB
  · exact (hother v hv).trans (le_mul_of_one_le_left hB (by exact_mod_cast Fintype.card_pos))

/-- Both directions of local balance are uniform on the actual region.
In particular the annulus stays away from the origin at every place. -/
theorem archRegion_balance : ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ArchPair K, archDomain p →
    ∀ v : InfinitePlace K,
      (archPairHeight p)^(1/(Module.finrank ℚ K:ℝ))/C ≤ placeHeight p v ∧
        placeHeight p v ≤ C*(archPairHeight p)^(1/(Module.finrank ℚ K:ℝ)) := by
  obtain ⟨R,hR,h⟩ := archRegionLog_bound (K := K)
  refine ⟨Real.exp (12*R),Real.one_le_exp (by positivity),?_⟩
  intro p hp v
  have hb := abs_le.mp (h p hp v)
  have hv : 1 ≤ (v.mult:ℝ) := one_le_mult
  have hM : 0 < archPairHeight p := archPairHeight_pos p hp.1
  let L := Real.log (archPairHeight p)/(Module.finrank ℚ K:ℝ)
  have hlog : -12*R ≤ Real.log (placeHeight p v)-L ∧
      Real.log (placeHeight p v)-L ≤ 12*R := by
    change -R ≤ (v.mult:ℝ)*(Real.log (placeHeight p v)-L)/12 ∧
      (v.mult:ℝ)*(Real.log (placeHeight p v)-L)/12 ≤ R at hb
    constructor
    · by_contra! hn
      have hh := mul_le_mul_of_nonpos_right hv (show Real.log (placeHeight p v)-L ≤ 0 by linarith)
      linarith only [hh,hn,hb.1]
    · by_contra! hn
      have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ Real.log (placeHeight p v)-L by linarith)
      linarith only [hh,hn,hb.2]
  constructor
  · apply (Real.log_le_log_iff
      (div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)) (placeHeight_pos p hp.1 v)).mp
    rw [Real.log_div (Real.rpow_pos_of_pos hM _).ne' (Real.exp_ne_zero _),
      Real.log_rpow hM,Real.log_exp,one_div_mul_eq_div]
    change L-12*R ≤ _
    linarith only [hlog.1]
  · apply (Real.log_le_log_iff (placeHeight_pos p hp.1 v)
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hM _))).mp
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hM _).ne',
      Real.log_exp,Real.log_rpow hM,one_div_mul_eq_div]
    change _ ≤ 12*R+L
    linarith only [hlog.2]

theorem archShell_box_bound {Z : ℝ} (hZ : 0 < Z) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ archShell (K := K) Z univ, ‖p‖ ≤ R := by
  obtain ⟨C,hC,h⟩ := archRegion_balance (K := K)
  let H := C*Z^(1/(Module.finrank ℚ K:ℝ))
  have hH : 0 < H := mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos hZ _)
  refine ⟨max (max H 1) 1,by positivity,?_⟩
  intro p hp
  have hp' : archDomain p ∧ archPairHeight p < Z := ⟨hp.1,hp.2.1⟩
  have hh (v : InfinitePlace K) : placeHeight p v ≤ H :=
    (h p hp'.1 v).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (archPairHeight_nonneg p) hp'.2.le (by positivity)) (by linarith))
  have h₁ (v : InfinitePlace K) : normAtPlace v p.1 ≤ max H 1 := by
    have h3 := (le_max_left (normAtPlace v p.1^3) (normAtPlace v p.2^2)).trans (hh v)
    by_cases hv : normAtPlace v p.1 ≤ 1
    · exact hv.trans (le_max_right _ _)
    · have hh' : normAtPlace v p.1 ≤ (normAtPlace v p.1)^3 := by
        simpa using (pow_le_pow_right₀ (le_of_not_ge hv) (show 1 ≤ 3 by decide))
      exact hh'.trans (h3.trans (le_max_left _ _))
  have h₂ (v : InfinitePlace K) : normAtPlace v p.2 ≤ max H 1 := by
    have h2 := (le_max_right (normAtPlace v p.1^3) (normAtPlace v p.2^2)).trans (hh v)
    by_cases hv : normAtPlace v p.2 ≤ 1
    · exact hv.trans (le_max_right _ _)
    · have hh' : normAtPlace v p.2 ≤ (normAtPlace v p.2)^2 := by
        simpa using (pow_le_pow_right₀ (le_of_not_ge hv) (show 1 ≤ 2 by decide))
      exact hh'.trans (h2.trans (le_max_left _ _))
  change max ‖p.1‖ ‖p.2‖ ≤ _
  rw [norm_eq_sup'_normAtPlace,norm_eq_sup'_normAtPlace]
  exact max_le (Finset.sup'_le _ _ fun v _ => (h₁ v).trans (le_max_left _ _))
    (Finset.sup'_le _ _ fun v _ => (h₂ v).trans (le_max_left _ _))

theorem shapeMeasure_finite : IsFiniteMeasure (shapeMeasure K) := by
  obtain ⟨R,hR,h⟩ := archShell_box_bound (K := K) (by norm_num : (0:ℝ)<1)
  refine ⟨?_⟩
  rw [shapeMeasure_apply MeasurableSet.univ]
  have hs : archShell (K := K) 1 univ ⊆ Metric.closedBall 0 R := by
    intro p hp
    simpa [Metric.mem_closedBall,dist_zero_right] using h p hp
  exact (measure_mono hs).trans_lt (isCompact_closedBall _ _).measure_lt_top

end SelmerRank
