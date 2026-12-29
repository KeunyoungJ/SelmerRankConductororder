import SelmerRank.QuarticBetaSiegelPacking
import SelmerRank.QuarticShellWindowBounds

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem quarticArchSiegelBody_growth
    (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) :
    ∃ B : ℝ, 0 < B ∧ ∀ Z ρ : ℝ, 1 ≤ Z → 0 ≤ ρ →
      ∀ g ∈ siegelBody (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C
        (quarticSiegelCutoff K Z ρ), quarticArchGrowth g B Z (ρ/2) := by
  obtain ⟨B,hB,hb⟩ := quarticArchSiegelBody_bound D Ω {1} C hc hΩ hC isCompact_singleton
  refine ⟨B,hB,?_⟩
  intro Z ρ hZ hρ g hg
  let M := B*Z^((ρ/2)/(Module.finrank ℚ K:ℝ))
  have hz := zero_lt_one.trans_le hZ
  have hM : 0 ≤ M := by unfold M; positivity
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro v
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  let f : QuarticArchSpace K := fun _ => BinaryQuartic.ofCoeffs (Pi.single j 1)
  have hf (w : InfinitePlace K) (k : Fin 5) : ‖(f w).coeffs k‖ ≤ 1 := by
    unfold f
    rw [BinaryQuartic.coeffs_ofCoeffs,Pi.single_apply]
    split <;> simp
  have h := hb _ (quarticSiegelCutoff_ge_one hZ hρ) g hg 1 rfl f 1 zero_le_one hf v i
  rw [one_smul,mul_one,quarticSiegelCutoff,←Real.rpow_mul_natCast hz.le] at h
  apply h.trans_eq
  unfold M
  congr 2
  push_cast
  ring

end SelmerRank
end

section
namespace SelmerRank
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def QuarticSiegelSupport (q : QuarticAdelicClass K) (H Z : ℝ) (g : QuarticArchGroup K)
    (f : BinaryQuartic K) : Prop :=
  quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
    ¬ f.projectiveRoots.Nonempty ∧ QuarticArchWindowSupport H Z g (quarticArchEmbedding f)

theorem quarticBetaSiegel_weighted (q : QuarticAdelicClass K)
    (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z : ℝ, 0 < Z →
      ∀ g ∈ siegelBandUnion (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C 0,
      ∀ w : BinaryQuartic K → ℝ≥0∞, (∀ f, w f ≠ 0 → w f ≤ 1 ∧ QuarticSiegelSupport q H Z g f) →
        ∑' f, w f ≤ ENNReal.ofReal (M * Z^(5/6:ℝ)) := by
  obtain ⟨M,hM,h⟩ := quarticBetaSiegel_count q D Ω C hc hΩ hC H hH
  refine ⟨M,hM,?_⟩
  intro Z hZ g hg w hw
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  let S := T.filter fun f => w f ≠ 0
  have hs (f) (hf : f ∈ S) := hw f (Finset.mem_filter.mp hf).2
  have he : ∑ f ∈ S, w f = ∑ f ∈ T, w f :=
    Finset.sum_filter_of_ne (fun _ _ hn => hn)
  rw [←he]
  have hb := h Z hZ g hg S (fun f hf => ⟨(hs f hf).2.1,(hs f hf).2.2.1⟩)
    (fun f hf => (hs f hf).2.2.2)
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  rw [ENNReal.ofReal_natCast]
  exact (Finset.sum_le_sum (fun f hf => (hs f hf).1)).trans_eq (by simp)

def quarticSiegelSaving (K : Type) [Field K] [NumberField K] (ρ : ℝ) : ℝ :=
  ρ / (4*(Module.finrank ℚ K:ℝ))

theorem quarticSiegelSaving_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < quarticSiegelSaving K ρ := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold quarticSiegelSaving
  positivity

/-- The same measurable domain works for every height, all cutoff exponents
and the full family of test windows. The estimate uses a single contracting
unipotent direction, sufficient for a positive power saving. -/
theorem quarticBetaArchGroup_truncation (hO : QuarticOrrSiegelCoverInput K)
    (q : QuarticAdelicClass K) :
    ∃ F : Set (QuarticArchGroup K), MeasurableSet F ∧
      IsFundamentalDomain (quarticBetaArchGroup q) F (quarticArchHaarMeasure K) ∧
      quarticArchHaarMeasure K F ≠ ⊤ ∧
      ∃ A : ℝ → Set (QuarticArchGroup K), (∀ t, MeasurableSet (A t) ∧ A t ⊆ F) ∧
      ∀ H : ℝ, 0 < H → ∃ B M : ℝ, 1 ≤ B ∧ 0 ≤ M ∧
      ∀ Z ρ : ℝ, 1 ≤ Z → 0 ≤ ρ →
      let body := A (quarticSiegelCutoff K Z ρ)
      (∀ g ∈ body, QuarticPoint.quarticArchGrowth g B Z (ρ/2)) ∧
      (∀ g ∈ body, ∀ y : Fin 5 → mixedSpace K, QuarticArchWindowSupport H Z g (archQuarticOfMixed y) →
        ∀ i, ‖y i‖ ≤ B * Z^(quarticBoxExponent K (ρ/2))) ∧
      (∀ w : QuarticArchGroup K → BinaryQuartic K → ℝ≥0∞,
        (∀ g ∈ F \ body, ∀ f, w g f ≠ 0 → w g f ≤ 1 ∧ QuarticSiegelSupport q H Z g f) →
        (∫⁻ g in F \ body, ∑' f, w g f ∂quarticArchHaarMeasure K) ≤
          ENNReal.ofReal (M * Z^(5/6-quarticSiegelSaving K ρ))) ∧
      quarticArchHaarMeasure K (F \ body) ≤ ENNReal.ofReal (M * Z^(-quarticSiegelSaving K ρ)) := by
  obtain ⟨D,Ω,C,hc,hΩ,hC,F,hF,hm,hfd,hfin,N,hN,hdecay⟩ := quarticBetaArchGroup_reduced_domain hO q
  let A := fun T => F ∩ siegelBody (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C T
  refine ⟨F,hm,hfd,hfin,A,fun t => ⟨hm.inter (siegelBody_measurable _ _ _ _ hc hC t),Set.inter_subset_left⟩,?_⟩
  intro H hH
  obtain ⟨R,hR,hgrow⟩ := quarticArchSiegelBody_growth D Ω C hc hΩ hC
  obtain ⟨B,hB,hbox⟩ := quarticArchSiegelBody_mixed_box D Ω C hc hΩ hC H hH
  obtain ⟨M,hM,hcount⟩ := quarticBetaSiegel_weighted q D Ω C hc hΩ hC H hH
  refine ⟨max B R,max (M*N.toReal) N.toReal,hB.trans (le_max_left _ _),le_trans ENNReal.toReal_nonneg (le_max_right _ _),?_⟩
  intro Z ρ hZ hρ body
  have hz := zero_lt_one.trans_le hZ
  have hs : 0 < Z^(quarticSiegelSaving K ρ) := by positivity
  have hvol : quarticArchHaarMeasure K (F \ body) ≤ ENNReal.ofReal
      (N.toReal * Z^(-quarticSiegelSaving K ρ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hN,
      Real.rpow_neg hz.le,ENNReal.ofReal_inv_of_pos hs]
    apply le_trans _ (hdecay _ (quarticSiegelCutoff_ge_one (K:=K) hZ hρ))
    exact measure_mono (fun _ h => ⟨h.1,fun hh => h.2 ⟨h.1,hh⟩⟩)
  refine ⟨?_,?_,?_,hvol.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))⟩
  · intro g hg
    exact (hgrow Z ρ hZ hρ g hg.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro g hg y hy i
    exact (hbox Z ρ hZ hρ g hg.2 y hy i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro w hw
  apply (setLIntegral_mono (measurable_const (a:=ENNReal.ofReal (M * Z^(5/6:ℝ))))
    (fun g (hg : g ∈ F \ body) => hcount Z hz g (hF hg.1) (w g) (hw g hg))).trans
  rw [setLIntegral_const]
  apply (mul_le_mul_right hvol _).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [sub_eq_add_neg,Real.rpow_add hz]
  exact (mul_mul_mul_comm _ _ _ _).le.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end SelmerRank
end
