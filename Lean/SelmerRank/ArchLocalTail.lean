import SelmerRank.ArchShapeBounds

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Module
open scoped ENNReal Classical Topology

namespace SelmerRank

variable {F : Type} [RCLike F]

def archLocalForm (a b : F) : F := 4*a^3 + 27*b^2

/-- Away from the weighted origin, a small value of the discriminant
forces the B-coordinate away from zero. -/
theorem localForm_B_lower {a b : F} {c e : ℝ} (hc : 0 < c) (he : e ≤ c)
    (h : c ≤ max (‖a‖^3) (‖b‖^2)) (hF : ‖archLocalForm a b‖ ≤ e) :
    Real.sqrt (c/54) ≤ ‖b‖ := by
  by_contra! hsmall
  have hb : ‖b‖^2 < c/54 := by
    have h' := mul_lt_mul_of_pos_right hsmall (Real.sqrt_pos.2 (by positivity : 0 < c/54))
    have h'' := mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg b)
    nlinarith [Real.sq_sqrt (show 0 ≤ c/54 by positivity)]
  have ha : c ≤ ‖a‖^3 := (le_max_iff.mp h).resolve_right (by linarith)
  have hh := norm_sub_le (archLocalForm a b) (27*b^2 : F)
  have h₁ : archLocalForm a b - 27*b^2 = 4*a^3 := by unfold archLocalForm; ring
  rw [h₁,norm_mul,norm_mul,norm_pow,norm_pow] at hh
  norm_num at hh
  nlinarith

/-- The fibres of the small-discriminant set lie in at most two balls
with radius linear in the discriminant threshold. This proof works
over both the reals and the complex numbers. -/
theorem localForm_fiber_cover {a b₀ : F} {e ρ : ℝ} (_he : 0 ≤ e)
    (hρ : 0 < ρ) (hb₀ : ρ ≤ ‖b₀‖) (h₀ : ‖archLocalForm a b₀‖ ≤ e) :
    {b : F | ‖archLocalForm a b‖ ≤ e} ⊆
      closedBall b₀ (2*e/(27*ρ)) ∪ closedBall (-b₀) (2*e/(27*ρ)) := by
  intro b hb
  change ‖archLocalForm a b‖ ≤ e at hb
  have hp := norm_sub_le (archLocalForm a b) (archLocalForm a b₀)
  have hh : archLocalForm a b - archLocalForm a b₀ = 27*(b-b₀)*(b+b₀) := by
    unfold archLocalForm
    ring
  rw [hh,norm_mul,norm_mul] at hp
  norm_num at hp
  have hprod : 27*‖b-b₀‖*‖b+b₀‖ ≤ 2*e := by linarith
  have hsum := norm_sub_le (b+b₀) (b-b₀)
  have heq : b+b₀-(b-b₀) = (2:F)*b₀ := by ring
  rw [heq,norm_mul] at hsum
  norm_num at hsum
  have hbig : ρ ≤ ‖b-b₀‖ ∨ ρ ≤ ‖b+b₀‖ := by
    by_contra! hh
    linarith
  simp only [mem_union,mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  rcases hbig with h|h
  · right
    apply (le_div_iff₀ (by positivity : 0 < 27*ρ)).mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (27:ℝ))) (norm_nonneg (b+b₀))
    nlinarith
  · left
    apply (le_div_iff₀ (by positivity : 0 < 27*ρ)).mpr
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 27*‖b-b₀‖ by positivity)
    nlinarith

def localAnnulusTail (c R e : ℝ) : Set (F × F) :=
  {p | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R ∧ c ≤ max (‖p.1‖^3) (‖p.2‖^2) ∧
    ‖archLocalForm p.1 p.2‖ ≤ e}

theorem localAnnulusTail_measurable (c R e : ℝ) : MeasurableSet (localAnnulusTail (F := F) c R e) := by
  apply IsClosed.measurableSet
  unfold localAnnulusTail archLocalForm
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
      ((isClosed_le (f := fun _ : F × F => c) (g := fun p => max (‖p.1‖^3) (‖p.2‖^2)) continuous_const (by fun_prop)).inter
        (isClosed_le (f := fun p : F × F => ‖4*p.1^3+27*p.2^2‖) (g := fun _ => e) (by fun_prop) continuous_const)))

theorem localAnnulusTail_fiber (c R e : ℝ) (hc : 0 < c) (he0 : 0 < e) (he : e ≤ c) (a : F) :
    volume (Prod.mk a ⁻¹' localAnnulusTail (F := F) c R e) ≤
      ENNReal.ofReal (2*(2/(27*Real.sqrt (c/54)))^(finrank ℝ F)) *
        volume (ball (0:F) 1) * ENNReal.ofReal (e^(finrank ℝ F)) := by
  let S := Prod.mk a ⁻¹' localAnnulusTail (F := F) c R e
  let ρ := Real.sqrt (c/54)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  by_cases hS : S.Nonempty
  · obtain ⟨b₀,hb₀⟩ := hS
    have hb : ρ ≤ ‖b₀‖ := localForm_B_lower hc he hb₀.2.2.1 hb₀.2.2.2
    have hsub : S ⊆ closedBall b₀ (2*e/(27*ρ)) ∪ closedBall (-b₀) (2*e/(27*ρ)) :=
      fun b hmem => localForm_fiber_cover he0.le hρ hb hb₀.2.2.2 hmem.2.2.2
    apply (measure_mono hsub).trans
    apply (measure_union_le _ _).trans_eq
    have hrad : 0 ≤ 2*e/(27*ρ) := by positivity
    rw [Measure.addHaar_closedBall _ _ hrad,Measure.addHaar_closedBall _ _ hrad]
    have heq : (2*e/(27*ρ))^finrank ℝ F = (2/(27*ρ))^finrank ℝ F*e^finrank ℝ F := by
      rw [show 2*e/(27*ρ) = (2/(27*ρ))*e by ring,mul_pow]
    rw [heq,ENNReal.ofReal_mul (by positivity),← two_mul,← ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [ρ]
    ring
  · change volume S ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hS,measure_empty]
    exact zero_le

/-- A quantitative small-discriminant volume on a bounded local annulus. -/
theorem localAnnulusTail_bound {c R : ℝ} (hc : 0 < c) (_hR : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ e : ℝ, 0 < e → e ≤ c →
      volume (localAnnulusTail (F := F) c R e) ≤ C * ENNReal.ofReal (e^(finrank ℝ F)) := by
  let C₀ := ENNReal.ofReal (2*(2/(27*Real.sqrt (c/54)))^(finrank ℝ F))
  let C := C₀ * volume (ball (0:F) 1) * volume (closedBall (0:F) R)
  have hC₀ : C₀ < ∞ := ENNReal.ofReal_lt_top
  have hCb : volume (ball (0:F) 1) < ∞ := measure_ball_lt_top
  have hCr : volume (closedBall (0:F) R) < ∞ := measure_closedBall_lt_top
  refine ⟨C,ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₀ hCb) hCr,?_⟩
  intro e he0 he
  have hS : localAnnulusTail (F := F) c R e ⊆ closedBall (0:F) R ×ˢ univ := by
    rintro ⟨a,b⟩ h
    exact ⟨by simpa [mem_closedBall,dist_zero_right] using h.1,mem_univ _⟩
  change (volume.prod volume) _ ≤ _
  rw [Measure.prod_apply (localAnnulusTail_measurable c R e)]
  have hle : ∀ a : F, volume (Prod.mk a ⁻¹' localAnnulusTail (F := F) c R e) ≤
      (closedBall (0:F) R).indicator
        (fun _ => C₀*volume (ball (0:F) 1)*ENNReal.ofReal (e^(finrank ℝ F))) a := by
    intro a
    by_cases ha : a ∈ closedBall (0:F) R
    · rw [indicator_of_mem ha]
      exact localAnnulusTail_fiber c R e hc he0 he a
    · have hempty : Prod.mk a ⁻¹' localAnnulusTail (F := F) c R e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact ha (hS hb).1
      rw [indicator_of_notMem ha,hempty,measure_empty]
  apply (lintegral_mono hle).trans_eq
  rw [lintegral_indicator measurableSet_closedBall,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  unfold C
  ac_rfl

end SelmerRank
