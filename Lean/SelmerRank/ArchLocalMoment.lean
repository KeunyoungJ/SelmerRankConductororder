import SelmerRank.SmallValueMoment

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Module
open scoped ENNReal Classical Topology

namespace SelmerRank
variable {F : Type} [RCLike F]

def localAnnulus (c R : ℝ) : Set (F × F) :=
  {p | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R ∧ c ≤ max (‖p.1‖^3) (‖p.2‖^2)}

theorem localAnnulus_measurable (c R : ℝ) : MeasurableSet (localAnnulus (F := F) c R) := by
  apply IsClosed.measurableSet
  unfold localAnnulus
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
      (isClosed_le (f := fun _ : F × F => c) (g := fun p => max (‖p.1‖^3) (‖p.2‖^2)) continuous_const (by fun_prop)))

theorem localAnnulus_restrict_finite (c R : ℝ) : IsFiniteMeasure
    ((volume : Measure (F × F)).restrict (localAnnulus c R)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hsub : localAnnulus (F := F) c R ⊆ closedBall (0:F × F) R := by
    intro p hp
    exact by simpa [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using ⟨hp.1,hp.2.1⟩
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-- The local annulus negative moment for either archimedean dimension. -/
theorem archLocalMoment (c R σ : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∫⁻ p in localAnnulus (F := F) c R,
      ENNReal.ofReal (‖archLocalForm p.1 p.2‖^(-((finrank ℝ F:ℝ)*σ))) ∂volume < ∞ := by
  let μ := (volume : Measure (F × F)).restrict (localAnnulus c R)
  let := localAnnulus_restrict_finite (F := F) c R
  obtain ⟨C,hC,h⟩ := localAnnulusTail_bound (F := F) hc hR
  let f := fun p : F × F => ‖archLocalForm p.1 p.2‖/c
  let d := (finrank ℝ F:ℝ)
  let a := d*σ
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℝ) (M := F))
  have ha : 0 < a := mul_pos hd hσ
  have had : a < d := by dsimp [a]; nlinarith
  have hf : Measurable f := by unfold f archLocalForm; fun_prop
  have hn (p : F × F) : 0 ≤ f p := div_nonneg (norm_nonneg _) hc.le
  have hsmall (e : ℝ) (he0 : 0 < e) (he : e ≤ 1) :
      μ {p | f p ≤ e} ≤ (C*ENNReal.ofReal (c^d))*ENNReal.ofReal (e^d) := by
    rw [Measure.restrict_apply (measurableSet_le hf measurable_const)]
    have heq : {p | f p ≤ e} ∩ localAnnulus c R = localAnnulusTail (F := F) c R (c*e) := by
      ext p
      simp only [f,localAnnulus,localAnnulusTail,mem_inter_iff,mem_ofPred_eq,div_le_iff₀ hc]
      rw [mul_comm e c]
      tauto
    rw [heq]
    have hh := h (c*e) (mul_pos hc he0) (by nlinarith : c*e ≤ c)
    apply hh.trans_eq
    dsimp [d]
    rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hc.le _),mul_assoc]
    simp only [Real.rpow_natCast]
  have hi := negativeMoment_of_smallValues μ f hf hn (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) ha had hsmall
  have heq : (fun p : F × F => ENNReal.ofReal (‖archLocalForm p.1 p.2‖^(-a))) =
      fun p => ENNReal.ofReal (c^(-a)) * ENNReal.ofReal (f p^(-a)) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),← Real.mul_rpow hc.le (hn p)]
    congr 2
    dsimp [f]
    field_simp
  change (∫⁻ p, ENNReal.ofReal (‖archLocalForm p.1 p.2‖^(-a)) ∂μ) < ∞
  rw [heq,lintegral_const_mul _ (hf.pow_const _).ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

end SelmerRank
